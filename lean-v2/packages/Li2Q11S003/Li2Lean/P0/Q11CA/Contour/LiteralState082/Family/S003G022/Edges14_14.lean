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
def q11EdgeS003G022082E0U : Rat := ((12016505901741412465729 : Rat) / 5103156446461967605000)
def q11EdgeS003G022082E0LogArgument : Rat := ((147101227691042217927467169977996355599501441 : Rat) / 26042205717066336838811277728069436025000000)
def q11EdgeS003G022082E0AtanArgument : Rat := ((12016505901741412465729 : Rat) / 1644631753450000000000)
theorem q11EdgeS003G022082E0U_exact : q11EdgeS003G022082X = q11EdgeS003G022082E0U := by
  have hBridge1 : q11EdgeS003G022082X = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
  have hBridge2 : q11EdgeS003G022082E0U = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12016505901741412465729 : Int) * 5103156446461967605000 = (12016505901741412465729 : Int) * 5103156446461967605000 := rfl
  have hBridge6 : q11EdgeS003G022082X = q11EdgeS003G022082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G022082E0LogArgument_exact : q11EdgeS003G022082E0U ^ 2 + q11EdgeS003G022082Y ^ 2 = q11EdgeS003G022082E0LogArgument := by
  have hBridge1 : q11EdgeS003G022082E0U = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
  have hInt2 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12016505901741412465729 : Int) * (12016505901741412465729 : Int) * (26042205717066336838811277728069436025000000 : Int) = (144396414086586196340564669977996355599501441 : Int) * 5103156446461967605000 * 5103156446461967605000 := rfl
  have hBridge6 : (q11EdgeS003G022082E0U * q11EdgeS003G022082E0U) = N3.frac (144396414086586196340564669977996355599501441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E0U ^ 2) = (q11EdgeS003G022082E0U * q11EdgeS003G022082E0U) := pow_two q11EdgeS003G022082E0U
  have hBridge8 : (q11EdgeS003G022082E0U ^ 2) = N3.frac (144396414086586196340564669977996355599501441) (26042205717066336838811277728069436025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144396414086586196340564669977996355599501441 : Int) * 1041688228682653473552451109122777441 + (108192544178240863476100000000000000 : Int) * 26042205717066336838811277728069436025000000) * (26042205717066336838811277728069436025000000 : Int) = (147101227691042217927467169977996355599501441 : Int) * 26042205717066336838811277728069436025000000 * 1041688228682653473552451109122777441 := rfl
  have hBridge21 : ((q11EdgeS003G022082E0U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = N3.frac (147101227691042217927467169977996355599501441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G022082E0LogArgument = N3.frac (147101227691042217927467169977996355599501441) (26042205717066336838811277728069436025000000) := rfl
  have hInt23 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147101227691042217927467169977996355599501441 : Int) * 26042205717066336838811277728069436025000000 = (147101227691042217927467169977996355599501441 : Int) * 26042205717066336838811277728069436025000000 := rfl
  have hBridge26 : ((q11EdgeS003G022082E0U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = q11EdgeS003G022082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G022082E0AtanArgument_exact : q11EdgeS003G022082E0U / q11EdgeS003G022082Y = q11EdgeS003G022082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G022082E0U = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
  have hBridge2 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328926350690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12016505901741412465729 : Int) * 1020631289292393521 * (1644631753450000000000 : Int) = (12016505901741412465729 : Int) * 5103156446461967605000 * (328926350690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G022082E0U / q11EdgeS003G022082Y) = N3.frac (12016505901741412465729) (1644631753450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G022082E0AtanArgument = N3.frac (12016505901741412465729) (1644631753450000000000) := rfl
  have hInt10 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12016505901741412465729 : Int) * 1644631753450000000000 = (12016505901741412465729 : Int) * 1644631753450000000000 := rfl
  have hBridge13 : (q11EdgeS003G022082E0U / q11EdgeS003G022082Y) = q11EdgeS003G022082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G022082E0LogK : Int := 3
def q11EdgeS003G022082E0LogDown : Rat := ((388166789863 : Rat) / 549755813888)
def q11EdgeS003G022082E0LogUp : Rat := ((776333579727 : Rat) / 1099511627776)
def q11EdgeS003G022082E0LogY : Rat := ((-161589024025 : Rat) / 937922603751)
theorem q11EdgeS003G022082E0LogK_exact : logRed q11EdgeS003G022082E0LogArgument = q11EdgeS003G022082E0LogK := by
  have hBridge1 : q11EdgeS003G022082E0LogArgument = N3.frac (147101227691042217927467169977996355599501441) (26042205717066336838811277728069436025000000) := rfl
  have hInt2 : (26042205717066336838811277728069436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7295641930330656260877199133055044112148161 : Int) * 147101227691042217927467169977996355599501441 + (-41209945747513307492014479824484609476457725 : Int) * 26042205717066336838811277728069436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G022082E0LogArgument.num = (147101227691042217927467169977996355599501441 : Int) ∧ q11EdgeS003G022082E0LogArgument.den = (26042205717066336838811277728069436025000000 : Nat) := N3.canonical hInt2 (7295641930330656260877199133055044112148161) (-41209945747513307492014479824484609476457725) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 147101227691042217927467169977996355599501441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (147101227691042217927467169977996355599501441 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 147101227691042217927467169977996355599501441 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26042205717066336838811277728069436025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26042205717066336838811277728069436025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26042205717066336838811277728069436025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (104168822868265347355245110912277744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147101227691042217927467169977996355599501441 : Int) * 1 * (104168822868265347355245110912277744100000000 : Int) = (147101227691042217927467169977996355599501441 : Int) * 26042205717066336838811277728069436025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G022082E0LogArgument / pow2z (2 : Int)) = N3.frac (147101227691042217927467169977996355599501441) (104168822868265347355245110912277744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (104168822868265347355245110912277744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104168822868265347355245110912277744099999999 rfl
  have hInt41 : (4 : Int) * 104168822868265347355245110912277744100000000 < (147101227691042217927467169977996355599501441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24628391600065264361421066284878090398504322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G022082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G022082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G022082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 147101227691042217927467169977996355599501441 : Int) - (Nat.log2 26042205717066336838811277728069436025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G022082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G022082E0LogDown_exact : rdn (q11EdgeS003G022082E0LogArgument / pow2z q11EdgeS003G022082E0LogK) = q11EdgeS003G022082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G022082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G022082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082E0LogArgument = N3.frac (147101227691042217927467169977996355599501441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (208337645736530694710490221824555488200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147101227691042217927467169977996355599501441 : Int) * 1 * (208337645736530694710490221824555488200000000 : Int) = (147101227691042217927467169977996355599501441 : Int) * 26042205717066336838811277728069436025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082E0LogArgument / pow2z q11EdgeS003G022082E0LogK) = N3.frac (147101227691042217927467169977996355599501441) (208337645736530694710490221824555488200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (208337645736530694710490221824555488200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (776333579726 : Int) * 208337645736530694710490221824555488200000000 ≤ (147101227691042217927467169977996355599501441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97738974694230049929877765178009494767625216 rfl
  have hInt18 : (147101227691042217927467169977996355599501441 : Int) * 1099511627776 < ((776333579726 : Int)+1) * 208337645736530694710490221824555488200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110598671042300644780612456646545993432374783 rfl
  have hBridge19 : (rdn (q11EdgeS003G022082E0LogArgument / pow2z q11EdgeS003G022082E0LogK)) = N3.frac (776333579726) 1099511627776 := root129_rdn_cert (776333579726 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082E0LogDown = N3.frac (388166789863) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (776333579726 : Int) * 549755813888 = (388166789863 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G022082E0LogArgument / pow2z q11EdgeS003G022082E0LogK)) = q11EdgeS003G022082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082E0LogUp_exact : rup (q11EdgeS003G022082E0LogArgument / pow2z q11EdgeS003G022082E0LogK) = q11EdgeS003G022082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G022082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G022082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082E0LogArgument = N3.frac (147101227691042217927467169977996355599501441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (208337645736530694710490221824555488200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147101227691042217927467169977996355599501441 : Int) * 1 * (208337645736530694710490221824555488200000000 : Int) = (147101227691042217927467169977996355599501441 : Int) * 26042205717066336838811277728069436025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082E0LogArgument / pow2z q11EdgeS003G022082E0LogK) = N3.frac (147101227691042217927467169977996355599501441) (208337645736530694710490221824555488200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (208337645736530694710490221824555488200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((776333579727 : Int)-1) * 208337645736530694710490221824555488200000000 < (147101227691042217927467169977996355599501441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97738974694230049929877765178009494767625215 rfl
  have hInt18 : (147101227691042217927467169977996355599501441 : Int) * 1099511627776 ≤ (776333579727 : Int) * 208337645736530694710490221824555488200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110598671042300644780612456646545993432374784 rfl
  have hBridge19 : (rup (q11EdgeS003G022082E0LogArgument / pow2z q11EdgeS003G022082E0LogK)) = N3.frac (776333579727) 1099511627776 := root129_rup_cert (776333579727 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082E0LogUp = N3.frac (776333579727) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (776333579727 : Int) * 1099511627776 = (776333579727 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G022082E0LogArgument / pow2z q11EdgeS003G022082E0LogK)) = q11EdgeS003G022082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082E0LogY_exact : logCoordinate q11EdgeS003G022082E0LogDown = q11EdgeS003G022082E0LogY := by
  have hBridge1 : q11EdgeS003G022082E0LogDown = N3.frac (388166789863) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((388166789863 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-161589024025 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G022082E0LogDown - (1 : Rat)) = N3.frac (-161589024025) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((388166789863 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (937922603751 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G022082E0LogDown + (1 : Rat)) = N3.frac (937922603751) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-161589024025 : Int) * 549755813888 * (937922603751 : Int) = (-161589024025 : Int) * 549755813888 * (937922603751 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G022082E0LogDown - (1 : Rat)) / (q11EdgeS003G022082E0LogDown + (1 : Rat))) = N3.frac (-161589024025) (937922603751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G022082E0LogDown = ((q11EdgeS003G022082E0LogDown - (1 : Rat)) / (q11EdgeS003G022082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G022082E0LogDown = N3.frac (-161589024025) (937922603751) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G022082E0LogY = N3.frac (-161589024025) (937922603751) := rfl
  have hInt23 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-161589024025 : Int) * 937922603751 = (-161589024025 : Int) * 937922603751 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G022082E0LogDown = q11EdgeS003G022082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G022082E0LogH0 : Rat := ((532136677075915048131236560489187556524110485676222280678471392009379611808719670114875811130423211439542961905687916876 : Rat) / 526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001)
def q11EdgeS003G022082E0LogH1 : Rat := ((203257211852054900816494228832789221813128276895012637456272645329871981885747737504173030638667 : Rat) / 598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001)
def q11EdgeS003G022082E0LogH2 : Rat := ((695547046420976836433368784732451146181373050158854804099249713271569376 : Rat) / 3403862581545769572830211671538188110571263375807468218805944823889050005)
def q11EdgeS003G022082E0LogH3 : Rat := ((113167040205309696784699719398968972155467854643 : Rat) / 773869997418655807101083120386850029043618540001)
def q11EdgeS003G022082E0LogH4 : Rat := ((100118040717836133300764 : Rat) / 879698810627055359270001)
def q11EdgeS003G022082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082E0LogP1 : Rat := ((26111012685352027200625 : Rat) / 879698810627055359270001)
def q11EdgeS003G022082E0LogP2 : Rat := ((681784983454614482627092753006229874000390625 : Rat) / 773869997418655807101083120386850029043618540001)
def q11EdgeS003G022082E0LogP3 : Rat := ((17802096351665960736814420876475038281673158960059682106875244140625 : Rat) / 680772516309153914566042334307637622114252675161493643761188964777810001)
def q11EdgeS003G022082E0LogP4 : Rat := ((464830763664208943825606783709850485619904523274126880239597471543341993089062652587890625 : Rat) / 598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001)
def q11EdgeS003G022082E0LogP5 : Rat := ((12137201966578029885217963599269973623736125614389676509343571463903939436025928036666311008663330173492431640625 : Rat) / 526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001)
def q11EdgeS003G022082E0LogP6 : Rat := ((316914634513998509606950050201527407822803551118463677222233471556683321354322489987864940581028702876029505563919372618198394775390625 : Rat) / 463451218961897232596323519069754966648163292427829199175081417884659794892991531641910961399445119938872197958148435346161360305046325655620001)
theorem q11EdgeS003G022082E0LogH6_exact : hsum (q11EdgeS003G022082E0LogY ^ 2) 6 0 = q11EdgeS003G022082E0LogH6 := by
  have hBridge1 : q11EdgeS003G022082E0LogY = N3.frac (-161589024025) (937922603751) := rfl
  have hInt2 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161589024025 : Int) * (-161589024025 : Int) * (879698810627055359270001 : Int) = (26111012685352027200625 : Int) * 937922603751 * 937922603751 := rfl
  have hBridge6 : (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) = N3.frac (26111012685352027200625) (879698810627055359270001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E0LogY ^ 2) = (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) := pow_two q11EdgeS003G022082E0LogY
  have hBridge8 : (q11EdgeS003G022082E0LogY ^ 2) = N3.frac (26111012685352027200625) (879698810627055359270001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G022082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G022082E0LogH5_exact : hsum (q11EdgeS003G022082E0LogY ^ 2) 5 1 = q11EdgeS003G022082E0LogH5 := by
  have hBridge1 : q11EdgeS003G022082E0LogY = N3.frac (-161589024025) (937922603751) := rfl
  have hInt2 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161589024025 : Int) * (-161589024025 : Int) * (879698810627055359270001 : Int) = (26111012685352027200625 : Int) * 937922603751 * 937922603751 := rfl
  have hBridge6 : (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) = N3.frac (26111012685352027200625) (879698810627055359270001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E0LogY ^ 2) = (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) := pow_two q11EdgeS003G022082E0LogY
  have hBridge8 : (q11EdgeS003G022082E0LogY ^ 2) = N3.frac (26111012685352027200625) (879698810627055359270001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26111012685352027200625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 879698810627055359270001 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G022082E0LogY ^ 2) * q11EdgeS003G022082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082E0LogY ^ 2) * q11EdgeS003G022082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082E0LogY ^ 2) * q11EdgeS003G022082E0LogH6)) = q11EdgeS003G022082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082E0LogY ^ 2) 5 0 q11EdgeS003G022082E0LogH6 q11EdgeS003G022082E0LogH5 q11EdgeS003G022082E0LogH6_exact hBridge32
theorem q11EdgeS003G022082E0LogH4_exact : hsum (q11EdgeS003G022082E0LogY ^ 2) 4 2 = q11EdgeS003G022082E0LogH4 := by
  have hBridge1 : q11EdgeS003G022082E0LogY = N3.frac (-161589024025) (937922603751) := rfl
  have hInt2 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161589024025 : Int) * (-161589024025 : Int) * (879698810627055359270001 : Int) = (26111012685352027200625 : Int) * 937922603751 * 937922603751 := rfl
  have hBridge6 : (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) = N3.frac (26111012685352027200625) (879698810627055359270001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E0LogY ^ 2) = (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) := pow_two q11EdgeS003G022082E0LogY
  have hBridge8 : (q11EdgeS003G022082E0LogY ^ 2) = N3.frac (26111012685352027200625) (879698810627055359270001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082E0LogH4 = N3.frac (100118040717836133300764) (879698810627055359270001) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26111012685352027200625 : Int) * (1 : Int) * (879698810627055359270001 : Int) = (2373728425941093381875 : Int) * 879698810627055359270001 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G022082E0LogY ^ 2) * q11EdgeS003G022082E0LogH5) = N3.frac (2373728425941093381875) (879698810627055359270001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 879698810627055359270001 + (2373728425941093381875 : Int) * 9) * (879698810627055359270001 : Int) = (100118040717836133300764 : Int) * 9 * 879698810627055359270001 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082E0LogY ^ 2) * q11EdgeS003G022082E0LogH5)) = N3.frac (100118040717836133300764) (879698810627055359270001) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100118040717836133300764 : Int) * 879698810627055359270001 = (100118040717836133300764 : Int) * 879698810627055359270001 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082E0LogY ^ 2) * q11EdgeS003G022082E0LogH5)) = q11EdgeS003G022082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082E0LogY ^ 2) 4 1 q11EdgeS003G022082E0LogH5 q11EdgeS003G022082E0LogH4 q11EdgeS003G022082E0LogH5_exact hBridge32
theorem q11EdgeS003G022082E0LogH3_exact : hsum (q11EdgeS003G022082E0LogY ^ 2) 3 3 = q11EdgeS003G022082E0LogH3 := by
  have hBridge1 : q11EdgeS003G022082E0LogY = N3.frac (-161589024025) (937922603751) := rfl
  have hInt2 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161589024025 : Int) * (-161589024025 : Int) * (879698810627055359270001 : Int) = (26111012685352027200625 : Int) * 937922603751 * 937922603751 := rfl
  have hBridge6 : (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) = N3.frac (26111012685352027200625) (879698810627055359270001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E0LogY ^ 2) = (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) := pow_two q11EdgeS003G022082E0LogY
  have hBridge8 : (q11EdgeS003G022082E0LogY ^ 2) = N3.frac (26111012685352027200625) (879698810627055359270001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082E0LogH3 = N3.frac (113167040205309696784699719398968972155467854643) (773869997418655807101083120386850029043618540001) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082E0LogH4 = N3.frac (100118040717836133300764) (879698810627055359270001) := rfl
  have hInt19 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (773869997418655807101083120386850029043618540001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26111012685352027200625 : Int) * (100118040717836133300764 : Int) * (773869997418655807101083120386850029043618540001 : Int) = (2614183431216010055973559343704682292093777500 : Int) * 879698810627055359270001 * 879698810627055359270001 := rfl
  have hBridge23 : ((q11EdgeS003G022082E0LogY ^ 2) * q11EdgeS003G022082E0LogH4) = N3.frac (2614183431216010055973559343704682292093777500) (773869997418655807101083120386850029043618540001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (773869997418655807101083120386850029043618540001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (773869997418655807101083120386850029043618540001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 773869997418655807101083120386850029043618540001 + (2614183431216010055973559343704682292093777500 : Int) * 7) * (773869997418655807101083120386850029043618540001 : Int) = (113167040205309696784699719398968972155467854643 : Int) * 7 * 773869997418655807101083120386850029043618540001 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082E0LogY ^ 2) * q11EdgeS003G022082E0LogH4)) = N3.frac (113167040205309696784699719398968972155467854643) (773869997418655807101083120386850029043618540001) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (773869997418655807101083120386850029043618540001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (773869997418655807101083120386850029043618540001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113167040205309696784699719398968972155467854643 : Int) * 773869997418655807101083120386850029043618540001 = (113167040205309696784699719398968972155467854643 : Int) * 773869997418655807101083120386850029043618540001 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082E0LogY ^ 2) * q11EdgeS003G022082E0LogH4)) = q11EdgeS003G022082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082E0LogY ^ 2) 3 2 q11EdgeS003G022082E0LogH4 q11EdgeS003G022082E0LogH3 q11EdgeS003G022082E0LogH4_exact hBridge32
theorem q11EdgeS003G022082E0LogH2_exact : hsum (q11EdgeS003G022082E0LogY ^ 2) 2 4 = q11EdgeS003G022082E0LogH2 := by
  have hBridge1 : q11EdgeS003G022082E0LogY = N3.frac (-161589024025) (937922603751) := rfl
  have hInt2 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161589024025 : Int) * (-161589024025 : Int) * (879698810627055359270001 : Int) = (26111012685352027200625 : Int) * 937922603751 * 937922603751 := rfl
  have hBridge6 : (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) = N3.frac (26111012685352027200625) (879698810627055359270001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E0LogY ^ 2) = (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) := pow_two q11EdgeS003G022082E0LogY
  have hBridge8 : (q11EdgeS003G022082E0LogY ^ 2) = N3.frac (26111012685352027200625) (879698810627055359270001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082E0LogH2 = N3.frac (695547046420976836433368784732451146181373050158854804099249713271569376) (3403862581545769572830211671538188110571263375807468218805944823889050005) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082E0LogH3 = N3.frac (113167040205309696784699719398968972155467854643) (773869997418655807101083120386850029043618540001) := rfl
  have hInt19 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (773869997418655807101083120386850029043618540001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (680772516309153914566042334307637622114252675161493643761188964777810001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26111012685352027200625 : Int) * (113167040205309696784699719398968972155467854643 : Int) * (680772516309153914566042334307637622114252675161493643761188964777810001 : Int) = (2954906022364584373465290084962704813424074999472232067612149698751875 : Int) * 879698810627055359270001 * 773869997418655807101083120386850029043618540001 := rfl
  have hBridge23 : ((q11EdgeS003G022082E0LogY ^ 2) * q11EdgeS003G022082E0LogH3) = N3.frac (2954906022364584373465290084962704813424074999472232067612149698751875) (680772516309153914566042334307637622114252675161493643761188964777810001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (680772516309153914566042334307637622114252675161493643761188964777810001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3403862581545769572830211671538188110571263375807468218805944823889050005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 680772516309153914566042334307637622114252675161493643761188964777810001 + (2954906022364584373465290084962704813424074999472232067612149698751875 : Int) * 5) * (3403862581545769572830211671538188110571263375807468218805944823889050005 : Int) = (695547046420976836433368784732451146181373050158854804099249713271569376 : Int) * 5 * 680772516309153914566042334307637622114252675161493643761188964777810001 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082E0LogY ^ 2) * q11EdgeS003G022082E0LogH3)) = N3.frac (695547046420976836433368784732451146181373050158854804099249713271569376) (3403862581545769572830211671538188110571263375807468218805944823889050005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3403862581545769572830211671538188110571263375807468218805944823889050005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3403862581545769572830211671538188110571263375807468218805944823889050005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (695547046420976836433368784732451146181373050158854804099249713271569376 : Int) * 3403862581545769572830211671538188110571263375807468218805944823889050005 = (695547046420976836433368784732451146181373050158854804099249713271569376 : Int) * 3403862581545769572830211671538188110571263375807468218805944823889050005 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082E0LogY ^ 2) * q11EdgeS003G022082E0LogH3)) = q11EdgeS003G022082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082E0LogY ^ 2) 2 3 q11EdgeS003G022082E0LogH3 q11EdgeS003G022082E0LogH2 q11EdgeS003G022082E0LogH3_exact hBridge32
theorem q11EdgeS003G022082E0LogH1_exact : hsum (q11EdgeS003G022082E0LogY ^ 2) 1 5 = q11EdgeS003G022082E0LogH1 := by
  have hBridge1 : q11EdgeS003G022082E0LogY = N3.frac (-161589024025) (937922603751) := rfl
  have hInt2 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161589024025 : Int) * (-161589024025 : Int) * (879698810627055359270001 : Int) = (26111012685352027200625 : Int) * 937922603751 * 937922603751 := rfl
  have hBridge6 : (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) = N3.frac (26111012685352027200625) (879698810627055359270001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E0LogY ^ 2) = (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) := pow_two q11EdgeS003G022082E0LogY
  have hBridge8 : (q11EdgeS003G022082E0LogY ^ 2) = N3.frac (26111012685352027200625) (879698810627055359270001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082E0LogH1 = N3.frac (203257211852054900816494228832789221813128276895012637456272645329871981885747737504173030638667) (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082E0LogH2 = N3.frac (695547046420976836433368784732451146181373050158854804099249713271569376) (3403862581545769572830211671538188110571263375807468218805944823889050005) := rfl
  have hInt19 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3403862581545769572830211671538188110571263375807468218805944823889050005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26111012685352027200625 : Int) * (695547046420976836433368784732451146181373050158854804099249713271569376 : Int) * (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 : Int) = (3632287550471452301171485179287934706342448807999960093654987726091890495563871807566751612000 : Int) * 879698810627055359270001 * 3403862581545769572830211671538188110571263375807468218805944823889050005 := rfl
  have hBridge23 : ((q11EdgeS003G022082E0LogY ^ 2) * q11EdgeS003G022082E0LogH2) = N3.frac (3632287550471452301171485179287934706342448807999960093654987726091890495563871807566751612000) (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 + (3632287550471452301171485179287934706342448807999960093654987726091890495563871807566751612000 : Int) * 3) * (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 : Int) = (203257211852054900816494228832789221813128276895012637456272645329871981885747737504173030638667 : Int) * 3 * 598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082E0LogY ^ 2) * q11EdgeS003G022082E0LogH2)) = N3.frac (203257211852054900816494228832789221813128276895012637456272645329871981885747737504173030638667) (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (203257211852054900816494228832789221813128276895012637456272645329871981885747737504173030638667 : Int) * 598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 = (203257211852054900816494228832789221813128276895012637456272645329871981885747737504173030638667 : Int) * 598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082E0LogY ^ 2) * q11EdgeS003G022082E0LogH2)) = q11EdgeS003G022082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082E0LogY ^ 2) 1 4 q11EdgeS003G022082E0LogH2 q11EdgeS003G022082E0LogH1 q11EdgeS003G022082E0LogH2_exact hBridge32
theorem q11EdgeS003G022082E0LogH0_exact : hsum (q11EdgeS003G022082E0LogY ^ 2) 0 6 = q11EdgeS003G022082E0LogH0 := by
  have hBridge1 : q11EdgeS003G022082E0LogY = N3.frac (-161589024025) (937922603751) := rfl
  have hInt2 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-161589024025 : Int) * (-161589024025 : Int) * (879698810627055359270001 : Int) = (26111012685352027200625 : Int) * 937922603751 * 937922603751 := rfl
  have hBridge6 : (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) = N3.frac (26111012685352027200625) (879698810627055359270001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E0LogY ^ 2) = (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) := pow_two q11EdgeS003G022082E0LogY
  have hBridge8 : (q11EdgeS003G022082E0LogY ^ 2) = N3.frac (26111012685352027200625) (879698810627055359270001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082E0LogH0 = N3.frac (532136677075915048131236560489187556524110485676222280678471392009379611808719670114875811130423211439542961905687916876) (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082E0LogH1 = N3.frac (203257211852054900816494228832789221813128276895012637456272645329871981885747737504173030638667) (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001) := rfl
  have hInt19 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26111012685352027200625 : Int) * (203257211852054900816494228832789221813128276895012637456272645329871981885747737504173030638667 : Int) * (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 : Int) = (5307251637058289925831019124670494604896346088503415124045422340814523008627087708154372728059649044722247299891566875 : Int) * 879698810627055359270001 * 598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 := rfl
  have hBridge23 : ((q11EdgeS003G022082E0LogY ^ 2) * q11EdgeS003G022082E0LogH1) = N3.frac (5307251637058289925831019124670494604896346088503415124045422340814523008627087708154372728059649044722247299891566875) (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 + (5307251637058289925831019124670494604896346088503415124045422340814523008627087708154372728059649044722247299891566875 : Int) * 1) * (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 : Int) = (532136677075915048131236560489187556524110485676222280678471392009379611808719670114875811130423211439542961905687916876 : Int) * 1 * 526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082E0LogY ^ 2) * q11EdgeS003G022082E0LogH1)) = N3.frac (532136677075915048131236560489187556524110485676222280678471392009379611808719670114875811130423211439542961905687916876) (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (532136677075915048131236560489187556524110485676222280678471392009379611808719670114875811130423211439542961905687916876 : Int) * 526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 = (532136677075915048131236560489187556524110485676222280678471392009379611808719670114875811130423211439542961905687916876 : Int) * 526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082E0LogY ^ 2) * q11EdgeS003G022082E0LogH1)) = q11EdgeS003G022082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082E0LogY ^ 2) 0 5 q11EdgeS003G022082E0LogH1 q11EdgeS003G022082E0LogH0 q11EdgeS003G022082E0LogH1_exact hBridge32
theorem q11EdgeS003G022082E0LogP0_exact : (q11EdgeS003G022082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G022082E0LogP0 := by
  have hBridge1 : q11EdgeS003G022082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G022082E0LogP1_exact : (q11EdgeS003G022082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G022082E0LogP1 := by
  have hBridge1 : q11EdgeS003G022082E0LogP1 = N3.frac (26111012685352027200625) (879698810627055359270001) := rfl
  have hBridge2 : q11EdgeS003G022082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082E0LogY = N3.frac (-161589024025) (937922603751) := rfl
  have hInt4 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-161589024025 : Int) * (-161589024025 : Int) * (879698810627055359270001 : Int) = (26111012685352027200625 : Int) * 937922603751 * 937922603751 := rfl
  have hBridge8 : (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) = N3.frac (26111012685352027200625) (879698810627055359270001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E0LogY ^ 2) = (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) := pow_two q11EdgeS003G022082E0LogY
  have hBridge10 : (q11EdgeS003G022082E0LogY ^ 2) = N3.frac (26111012685352027200625) (879698810627055359270001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26111012685352027200625 : Int) * (879698810627055359270001 : Int) = (26111012685352027200625 : Int) * 1 * 879698810627055359270001 := rfl
  have hBridge15 : (q11EdgeS003G022082E0LogP0 * (q11EdgeS003G022082E0LogY ^ 2)) = N3.frac (26111012685352027200625) (879698810627055359270001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26111012685352027200625 : Int) * 879698810627055359270001 = (26111012685352027200625 : Int) * 879698810627055359270001 := rfl
  have hBridge19 : (q11EdgeS003G022082E0LogP0 * (q11EdgeS003G022082E0LogY ^ 2)) = q11EdgeS003G022082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E0LogY ^ 2) 0 q11EdgeS003G022082E0LogP0 q11EdgeS003G022082E0LogP1 q11EdgeS003G022082E0LogP0_exact hBridge19
theorem q11EdgeS003G022082E0LogP2_exact : (q11EdgeS003G022082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G022082E0LogP2 := by
  have hBridge1 : q11EdgeS003G022082E0LogP2 = N3.frac (681784983454614482627092753006229874000390625) (773869997418655807101083120386850029043618540001) := rfl
  have hBridge2 : q11EdgeS003G022082E0LogP1 = N3.frac (26111012685352027200625) (879698810627055359270001) := rfl
  have hBridge3 : q11EdgeS003G022082E0LogY = N3.frac (-161589024025) (937922603751) := rfl
  have hInt4 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-161589024025 : Int) * (-161589024025 : Int) * (879698810627055359270001 : Int) = (26111012685352027200625 : Int) * 937922603751 * 937922603751 := rfl
  have hBridge8 : (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) = N3.frac (26111012685352027200625) (879698810627055359270001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E0LogY ^ 2) = (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) := pow_two q11EdgeS003G022082E0LogY
  have hBridge10 : (q11EdgeS003G022082E0LogY ^ 2) = N3.frac (26111012685352027200625) (879698810627055359270001) := hBridge9.trans hBridge8
  have hInt11 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (773869997418655807101083120386850029043618540001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26111012685352027200625 : Int) * (26111012685352027200625 : Int) * (773869997418655807101083120386850029043618540001 : Int) = (681784983454614482627092753006229874000390625 : Int) * 879698810627055359270001 * 879698810627055359270001 := rfl
  have hBridge15 : (q11EdgeS003G022082E0LogP1 * (q11EdgeS003G022082E0LogY ^ 2)) = N3.frac (681784983454614482627092753006229874000390625) (773869997418655807101083120386850029043618540001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (773869997418655807101083120386850029043618540001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (773869997418655807101083120386850029043618540001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (681784983454614482627092753006229874000390625 : Int) * 773869997418655807101083120386850029043618540001 = (681784983454614482627092753006229874000390625 : Int) * 773869997418655807101083120386850029043618540001 := rfl
  have hBridge19 : (q11EdgeS003G022082E0LogP1 * (q11EdgeS003G022082E0LogY ^ 2)) = q11EdgeS003G022082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E0LogY ^ 2) 1 q11EdgeS003G022082E0LogP1 q11EdgeS003G022082E0LogP2 q11EdgeS003G022082E0LogP1_exact hBridge19
theorem q11EdgeS003G022082E0LogP3_exact : (q11EdgeS003G022082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G022082E0LogP3 := by
  have hBridge1 : q11EdgeS003G022082E0LogP3 = N3.frac (17802096351665960736814420876475038281673158960059682106875244140625) (680772516309153914566042334307637622114252675161493643761188964777810001) := rfl
  have hBridge2 : q11EdgeS003G022082E0LogP2 = N3.frac (681784983454614482627092753006229874000390625) (773869997418655807101083120386850029043618540001) := rfl
  have hBridge3 : q11EdgeS003G022082E0LogY = N3.frac (-161589024025) (937922603751) := rfl
  have hInt4 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-161589024025 : Int) * (-161589024025 : Int) * (879698810627055359270001 : Int) = (26111012685352027200625 : Int) * 937922603751 * 937922603751 := rfl
  have hBridge8 : (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) = N3.frac (26111012685352027200625) (879698810627055359270001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E0LogY ^ 2) = (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) := pow_two q11EdgeS003G022082E0LogY
  have hBridge10 : (q11EdgeS003G022082E0LogY ^ 2) = N3.frac (26111012685352027200625) (879698810627055359270001) := hBridge9.trans hBridge8
  have hInt11 : (773869997418655807101083120386850029043618540001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (680772516309153914566042334307637622114252675161493643761188964777810001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (681784983454614482627092753006229874000390625 : Int) * (26111012685352027200625 : Int) * (680772516309153914566042334307637622114252675161493643761188964777810001 : Int) = (17802096351665960736814420876475038281673158960059682106875244140625 : Int) * 773869997418655807101083120386850029043618540001 * 879698810627055359270001 := rfl
  have hBridge15 : (q11EdgeS003G022082E0LogP2 * (q11EdgeS003G022082E0LogY ^ 2)) = N3.frac (17802096351665960736814420876475038281673158960059682106875244140625) (680772516309153914566042334307637622114252675161493643761188964777810001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (680772516309153914566042334307637622114252675161493643761188964777810001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (680772516309153914566042334307637622114252675161493643761188964777810001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17802096351665960736814420876475038281673158960059682106875244140625 : Int) * 680772516309153914566042334307637622114252675161493643761188964777810001 = (17802096351665960736814420876475038281673158960059682106875244140625 : Int) * 680772516309153914566042334307637622114252675161493643761188964777810001 := rfl
  have hBridge19 : (q11EdgeS003G022082E0LogP2 * (q11EdgeS003G022082E0LogY ^ 2)) = q11EdgeS003G022082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E0LogY ^ 2) 2 q11EdgeS003G022082E0LogP2 q11EdgeS003G022082E0LogP3 q11EdgeS003G022082E0LogP2_exact hBridge19
theorem q11EdgeS003G022082E0LogP4_exact : (q11EdgeS003G022082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G022082E0LogP4 := by
  have hBridge1 : q11EdgeS003G022082E0LogP4 = N3.frac (464830763664208943825606783709850485619904523274126880239597471543341993089062652587890625) (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001) := rfl
  have hBridge2 : q11EdgeS003G022082E0LogP3 = N3.frac (17802096351665960736814420876475038281673158960059682106875244140625) (680772516309153914566042334307637622114252675161493643761188964777810001) := rfl
  have hBridge3 : q11EdgeS003G022082E0LogY = N3.frac (-161589024025) (937922603751) := rfl
  have hInt4 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-161589024025 : Int) * (-161589024025 : Int) * (879698810627055359270001 : Int) = (26111012685352027200625 : Int) * 937922603751 * 937922603751 := rfl
  have hBridge8 : (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) = N3.frac (26111012685352027200625) (879698810627055359270001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E0LogY ^ 2) = (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) := pow_two q11EdgeS003G022082E0LogY
  have hBridge10 : (q11EdgeS003G022082E0LogY ^ 2) = N3.frac (26111012685352027200625) (879698810627055359270001) := hBridge9.trans hBridge8
  have hInt11 : (680772516309153914566042334307637622114252675161493643761188964777810001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17802096351665960736814420876475038281673158960059682106875244140625 : Int) * (26111012685352027200625 : Int) * (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 : Int) = (464830763664208943825606783709850485619904523274126880239597471543341993089062652587890625 : Int) * 680772516309153914566042334307637622114252675161493643761188964777810001 * 879698810627055359270001 := rfl
  have hBridge15 : (q11EdgeS003G022082E0LogP3 * (q11EdgeS003G022082E0LogY ^ 2)) = N3.frac (464830763664208943825606783709850485619904523274126880239597471543341993089062652587890625) (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (464830763664208943825606783709850485619904523274126880239597471543341993089062652587890625 : Int) * 598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 = (464830763664208943825606783709850485619904523274126880239597471543341993089062652587890625 : Int) * 598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 := rfl
  have hBridge19 : (q11EdgeS003G022082E0LogP3 * (q11EdgeS003G022082E0LogY ^ 2)) = q11EdgeS003G022082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E0LogY ^ 2) 3 q11EdgeS003G022082E0LogP3 q11EdgeS003G022082E0LogP4 q11EdgeS003G022082E0LogP3_exact hBridge19
theorem q11EdgeS003G022082E0LogP5_exact : (q11EdgeS003G022082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G022082E0LogP5 := by
  have hBridge1 : q11EdgeS003G022082E0LogP5 = N3.frac (12137201966578029885217963599269973623736125614389676509343571463903939436025928036666311008663330173492431640625) (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001) := rfl
  have hBridge2 : q11EdgeS003G022082E0LogP4 = N3.frac (464830763664208943825606783709850485619904523274126880239597471543341993089062652587890625) (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001) := rfl
  have hBridge3 : q11EdgeS003G022082E0LogY = N3.frac (-161589024025) (937922603751) := rfl
  have hInt4 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-161589024025 : Int) * (-161589024025 : Int) * (879698810627055359270001 : Int) = (26111012685352027200625 : Int) * 937922603751 * 937922603751 := rfl
  have hBridge8 : (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) = N3.frac (26111012685352027200625) (879698810627055359270001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E0LogY ^ 2) = (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) := pow_two q11EdgeS003G022082E0LogY
  have hBridge10 : (q11EdgeS003G022082E0LogY ^ 2) = N3.frac (26111012685352027200625) (879698810627055359270001) := hBridge9.trans hBridge8
  have hInt11 : (598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (464830763664208943825606783709850485619904523274126880239597471543341993089062652587890625 : Int) * (26111012685352027200625 : Int) * (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 : Int) = (12137201966578029885217963599269973623736125614389676509343571463903939436025928036666311008663330173492431640625 : Int) * 598874772904750345545968230960503861320357484261038032087852972811340274170551597089818837080001 * 879698810627055359270001 := rfl
  have hBridge15 : (q11EdgeS003G022082E0LogP4 * (q11EdgeS003G022082E0LogY ^ 2)) = N3.frac (12137201966578029885217963599269973623736125614389676509343571463903939436025928036666311008663330173492431640625) (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12137201966578029885217963599269973623736125614389676509343571463903939436025928036666311008663330173492431640625 : Int) * 526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 = (12137201966578029885217963599269973623736125614389676509343571463903939436025928036666311008663330173492431640625 : Int) * 526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 := rfl
  have hBridge19 : (q11EdgeS003G022082E0LogP4 * (q11EdgeS003G022082E0LogY ^ 2)) = q11EdgeS003G022082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E0LogY ^ 2) 4 q11EdgeS003G022082E0LogP4 q11EdgeS003G022082E0LogP5 q11EdgeS003G022082E0LogP4_exact hBridge19
theorem q11EdgeS003G022082E0LogP6_exact : (q11EdgeS003G022082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G022082E0LogP6 := by
  have hBridge1 : q11EdgeS003G022082E0LogP6 = N3.frac (316914634513998509606950050201527407822803551118463677222233471556683321354322489987864940581028702876029505563919372618198394775390625) (463451218961897232596323519069754966648163292427829199175081417884659794892991531641910961399445119938872197958148435346161360305046325655620001) := rfl
  have hBridge2 : q11EdgeS003G022082E0LogP5 = N3.frac (12137201966578029885217963599269973623736125614389676509343571463903939436025928036666311008663330173492431640625) (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001) := rfl
  have hBridge3 : q11EdgeS003G022082E0LogY = N3.frac (-161589024025) (937922603751) := rfl
  have hInt4 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-161589024025 : Int) * (-161589024025 : Int) * (879698810627055359270001 : Int) = (26111012685352027200625 : Int) * 937922603751 * 937922603751 := rfl
  have hBridge8 : (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) = N3.frac (26111012685352027200625) (879698810627055359270001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E0LogY ^ 2) = (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) := pow_two q11EdgeS003G022082E0LogY
  have hBridge10 : (q11EdgeS003G022082E0LogY ^ 2) = N3.frac (26111012685352027200625) (879698810627055359270001) := hBridge9.trans hBridge8
  have hInt11 : (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (463451218961897232596323519069754966648163292427829199175081417884659794892991531641910961399445119938872197958148435346161360305046325655620001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12137201966578029885217963599269973623736125614389676509343571463903939436025928036666311008663330173492431640625 : Int) * (26111012685352027200625 : Int) * (463451218961897232596323519069754966648163292427829199175081417884659794892991531641910961399445119938872197958148435346161360305046325655620001 : Int) = (316914634513998509606950050201527407822803551118463677222233471556683321354322489987864940581028702876029505563919372618198394775390625 : Int) * 526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 * 879698810627055359270001 := rfl
  have hBridge15 : (q11EdgeS003G022082E0LogP5 * (q11EdgeS003G022082E0LogY ^ 2)) = N3.frac (316914634513998509606950050201527407822803551118463677222233471556683321354322489987864940581028702876029505563919372618198394775390625) (463451218961897232596323519069754966648163292427829199175081417884659794892991531641910961399445119938872197958148435346161360305046325655620001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (463451218961897232596323519069754966648163292427829199175081417884659794892991531641910961399445119938872197958148435346161360305046325655620001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (463451218961897232596323519069754966648163292427829199175081417884659794892991531641910961399445119938872197958148435346161360305046325655620001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (316914634513998509606950050201527407822803551118463677222233471556683321354322489987864940581028702876029505563919372618198394775390625 : Int) * 463451218961897232596323519069754966648163292427829199175081417884659794892991531641910961399445119938872197958148435346161360305046325655620001 = (316914634513998509606950050201527407822803551118463677222233471556683321354322489987864940581028702876029505563919372618198394775390625 : Int) * 463451218961897232596323519069754966648163292427829199175081417884659794892991531641910961399445119938872197958148435346161360305046325655620001 := rfl
  have hBridge19 : (q11EdgeS003G022082E0LogP5 * (q11EdgeS003G022082E0LogY ^ 2)) = q11EdgeS003G022082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E0LogY ^ 2) 5 q11EdgeS003G022082E0LogP5 q11EdgeS003G022082E0LogP6 q11EdgeS003G022082E0LogP5_exact hBridge19
def q11EdgeS003G022082E0LogPositive : QI := ⟨((1903697131193 : Rat) / 1099511627776), ((1903697131729 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G022082E0LogPositive_exact : logPos q11EdgeS003G022082E0LogArgument q11EdgeS003G022082E0LogK = q11EdgeS003G022082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G022082E0LogArgument q11EdgeS003G022082E0LogK q11EdgeS003G022082E0LogDown q11EdgeS003G022082E0LogUp q11EdgeS003G022082E0LogY q11EdgeS003G022082E0LogH0 q11EdgeS003G022082E0LogP6 q11EdgeS003G022082E0LogPositive
    q11EdgeS003G022082E0LogDown_exact q11EdgeS003G022082E0LogUp_exact q11EdgeS003G022082E0LogY_exact q11EdgeS003G022082E0LogH0_exact q11EdgeS003G022082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082E0LogDown = N3.frac (388166789863) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G022082E0LogUp = N3.frac (776333579727) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082E0LogY = N3.frac (-161589024025) (937922603751) := rfl
  have hBridge7 : q11EdgeS003G022082E0LogH0 = N3.frac (532136677075915048131236560489187556524110485676222280678471392009379611808719670114875811130423211439542961905687916876) (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001) := rfl
  have hBridge8 : q11EdgeS003G022082E0LogP6 = N3.frac (316914634513998509606950050201527407822803551118463677222233471556683321354322489987864940581028702876029505563919372618198394775390625) (463451218961897232596323519069754966648163292427829199175081417884659794892991531641910961399445119938872197958148435346161360305046325655620001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (388166789863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388166789862 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G022082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (937922603751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937922603750 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-161589024025 : Int) * 1 < (0 : Int) * 937922603751 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161589024024 rfl
  have hBridge16 : q11EdgeS003G022082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G022082E0LogY) = N3.frac (161589024025) (937922603751) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-161589024025) (937922603751))
  have hInt18 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (494125226440255846504736999439491576117933815017848444043391111673713518583401363220773705589696794033878193719898988149790031453751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-161589024025 : Int) * (532136677075915048131236560489187556524110485676222280678471392009379611808719670114875811130423211439542961905687916876 : Int) * (494125226440255846504736999439491576117933815017848444043391111673713518583401363220773705589696794033878193719898988149790031453751 : Int) = (-85987446296603703461337415925845693823905534761689500483793807063678835117904376478682741954645318721721962506397864584228166945900 : Int) * 937922603751 * 526829425438856758205405541364517061919214139587718865554425969668565088800092582406721438402363562394820714605796350001 := rfl
  have hBridge22 : (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogH0) = N3.frac (-85987446296603703461337415925845693823905534761689500483793807063678835117904376478682741954645318721721962506397864584228166945900) (494125226440255846504736999439491576117933815017848444043391111673713518583401363220773705589696794033878193719898988149790031453751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (494125226440255846504736999439491576117933815017848444043391111673713518583401363220773705589696794033878193719898988149790031453751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (494125226440255846504736999439491576117933815017848444043391111673713518583401363220773705589696794033878193719898988149790031453751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-85987446296603703461337415925845693823905534761689500483793807063678835117904376478682741954645318721721962506397864584228166945900 : Int) * (494125226440255846504736999439491576117933815017848444043391111673713518583401363220773705589696794033878193719898988149790031453751 : Int) = (-171974892593207406922674831851691387647811069523379000967587614127357670235808752957365483909290637443443925012795729168456333891800 : Int) * 1 * 494125226440255846504736999439491576117933815017848444043391111673713518583401363220773705589696794033878193719898988149790031453751 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogH0)) = N3.frac (-171974892593207406922674831851691387647811069523379000967587614127357670235808752957365483909290637443443925012795729168456333891800) (494125226440255846504736999439491576117933815017848444043391111673713518583401363220773705589696794033878193719898988149790031453751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (463451218961897232596323519069754966648163292427829199175081417884659794892991531641910961399445119938872197958148435346161360305046325655620001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (434681374000317475655625024915863679712209480355730384742997544779797013426860229779174633073075221659697497867330886206818344060297105383594583484153223751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161589024025 : Int) * (316914634513998509606950050201527407822803551118463677222233471556683321354322489987864940581028702876029505563919372618198394775390625 : Int) * (434681374000317475655625024915863679712209480355730384742997544779797013426860229779174633073075221659697497867330886206818344060297105383594583484153223751 : Int) = (51209926490356599367691644968989568394374975964536742759753329699532055363640412372246929842003044528249318371177038675164987565577030181884765625 : Int) * 937922603751 * 463451218961897232596323519069754966648163292427829199175081417884659794892991531641910961399445119938872197958148435346161360305046325655620001 := rfl
  have hBridge32 : ((-q11EdgeS003G022082E0LogY) * q11EdgeS003G022082E0LogP6) = N3.frac (51209926490356599367691644968989568394374975964536742759753329699532055363640412372246929842003044528249318371177038675164987565577030181884765625) (434681374000317475655625024915863679712209480355730384742997544779797013426860229779174633073075221659697497867330886206818344060297105383594583484153223751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (937922603751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-161589024025 : Int) * (-161589024025 : Int) * (879698810627055359270001 : Int) = (26111012685352027200625 : Int) * 937922603751 * 937922603751 := rfl
  have hBridge37 : (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) = N3.frac (26111012685352027200625) (879698810627055359270001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G022082E0LogY ^ 2) = (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogY) := pow_two q11EdgeS003G022082E0LogY
  have hBridge39 : (q11EdgeS003G022082E0LogY ^ 2) = N3.frac (26111012685352027200625) (879698810627055359270001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 879698810627055359270001 - (26111012685352027200625 : Int) * 1) * (879698810627055359270001 : Int) = (853587797941703332069376 : Int) * 1 * 879698810627055359270001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G022082E0LogY ^ 2)) = N3.frac (853587797941703332069376) (879698810627055359270001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (434681374000317475655625024915863679712209480355730384742997544779797013426860229779174633073075221659697497867330886206818344060297105383594583484153223751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (879698810627055359270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (421779263944583512332672466711456425021528921042194835173413287000301321232998549425325584693422775463949723154119433048373064372765523398808953820467429376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (853587797941703332069376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (51209926490356599367691644968989568394374975964536742759753329699532055363640412372246929842003044528249318371177038675164987565577030181884765625 : Int) * 879698810627055359270001 * (421779263944583512332672466711456425021528921042194835173413287000301321232998549425325584693422775463949723154119433048373064372765523398808953820467429376 : Int) = (51209926490356599367691644968989568394374975964536742759753329699532055363640412372246929842003044528249318371177038675164987565577030181884765625 : Int) * 434681374000317475655625024915863679712209480355730384742997544779797013426860229779174633073075221659697497867330886206818344060297105383594583484153223751 * (853587797941703332069376 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G022082E0LogY) * q11EdgeS003G022082E0LogP6) / ((1 : Rat) - (q11EdgeS003G022082E0LogY ^ 2))) = N3.frac (51209926490356599367691644968989568394374975964536742759753329699532055363640412372246929842003044528249318371177038675164987565577030181884765625) (421779263944583512332672466711456425021528921042194835173413287000301321232998549425325584693422775463949723154119433048373064372765523398808953820467429376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (421779263944583512332672466711456425021528921042194835173413287000301321232998549425325584693422775463949723154119433048373064372765523398808953820467429376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (210889631972291756166336233355728212510764460521097417586706643500150660616499274712662792346711387731974861577059716524186532186382761699404476910233714688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (51209926490356599367691644968989568394374975964536742759753329699532055363640412372246929842003044528249318371177038675164987565577030181884765625 : Int) * (210889631972291756166336233355728212510764460521097417586706643500150660616499274712662792346711387731974861577059716524186532186382761699404476910233714688 : Int) = (51209926490356599367691644968989568394374975964536742759753329699532055363640412372246929842003044528249318371177038675164987565577030181884765625 : Int) * 1 * 421779263944583512332672466711456425021528921042194835173413287000301321232998549425325584693422775463949723154119433048373064372765523398808953820467429376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G022082E0LogY) * q11EdgeS003G022082E0LogP6) / ((1 : Rat) - (q11EdgeS003G022082E0LogY ^ 2)))) = N3.frac (51209926490356599367691644968989568394374975964536742759753329699532055363640412372246929842003044528249318371177038675164987565577030181884765625) (210889631972291756166336233355728212510764460521097417586706643500150660616499274712662792346711387731974861577059716524186532186382761699404476910233714688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G022082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G022082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G022082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G022082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((776333579727 : Int) * 549755813888 - (388166789863 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G022082E0LogUp - q11EdgeS003G022082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (776333579726 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (388166789863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (776333579726 : Int) = (1 : Int) * 1099511627776 * (388166789863 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G022082E0LogUp - q11EdgeS003G022082E0LogDown) / q11EdgeS003G022082E0LogDown) = N3.frac (1) (776333579726) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (494125226440255846504736999439491576117933815017848444043391111673713518583401363220773705589696794033878193719898988149790031453751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (210889631972291756166336233355728212510764460521097417586706643500150660616499274712662792346711387731974861577059716524186532186382761699404476910233714688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (210889631972291756166336233355728212510764460521097417586706643500150660616499274712662792346711387731974861577059716524186532186382761699404476910233714688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-171974892593207406922674831851691387647811069523379000967587614127357670235808752957365483909290637443443925012795729168456333891800 : Int) * 210889631972291756166336233355728212510764460521097417586706643500150660616499274712662792346711387731974861577059716524186532186382761699404476910233714688 - (51209926490356599367691644968989568394374975964536742759753329699532055363640412372246929842003044528249318371177038675164987565577030181884765625 : Int) * 494125226440255846504736999439491576117933815017848444043391111673713518583401363220773705589696794033878193719898988149790031453751) * (210889631972291756166336233355728212510764460521097417586706643500150660616499274712662792346711387731974861577059716524186532186382761699404476910233714688 : Int) = (-73397834986158355003609111808861542407046099106807570873580831668113196181745461705996778591729800458211333974895096508624803911360304462478737230723524025 : Int) * 494125226440255846504736999439491576117933815017848444043391111673713518583401363220773705589696794033878193719898988149790031453751 * 210889631972291756166336233355728212510764460521097417586706643500150660616499274712662792346711387731974861577059716524186532186382761699404476910233714688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082E0LogY) * q11EdgeS003G022082E0LogP6) / ((1 : Rat) - (q11EdgeS003G022082E0LogY ^ 2))))) = N3.frac (-73397834986158355003609111808861542407046099106807570873580831668113196181745461705996778591729800458211333974895096508624803911360304462478737230723524025) (210889631972291756166336233355728212510764460521097417586706643500150660616499274712662792346711387731974861577059716524186532186382761699404476910233714688) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G022082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (210889631972291756166336233355728212510764460521097417586706643500150660616499274712662792346711387731974861577059716524186532186382761699404476910233714688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (100560012804170492251556507757057291274435262928532322686532327413630800541162145000773807690959638467776709354905946981518999188605671739294279532544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-73397834986158355003609111808861542407046099106807570873580831668113196181745461705996778591729800458211333974895096508624803911360304462478737230723524025 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 210889631972291756166336233355728212510764460521097417586706643500150660616499274712662792346711387731974861577059716524186532186382761699404476910233714688) * (100560012804170492251556507757057291274435262928532322686532327413630800541162145000773807690959638467776709354905946981518999188605671739294279532544000000000000000000000 : Int) = (174109853003786674714521451744864310910549100784083106285105914240377145063757543633677350468363807043262082129539086476845945596798343249878359012456590228148883835922419 : Int) * 210889631972291756166336233355728212510764460521097417586706643500150660616499274712662792346711387731974861577059716524186532186382761699404476910233714688 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082E0LogY) * q11EdgeS003G022082E0LogP6) / ((1 : Rat) - (q11EdgeS003G022082E0LogY ^ 2))))) + ((q11EdgeS003G022082E0LogK : Rat) * L2.lo)) = N3.frac (174109853003786674714521451744864310910549100784083106285105914240377145063757543633677350468363807043262082129539086476845945596798343249878359012456590228148883835922419) (100560012804170492251556507757057291274435262928532322686532327413630800541162145000773807690959638467776709354905946981518999188605671739294279532544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (494125226440255846504736999439491576117933815017848444043391111673713518583401363220773705589696794033878193719898988149790031453751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (210889631972291756166336233355728212510764460521097417586706643500150660616499274712662792346711387731974861577059716524186532186382761699404476910233714688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (70296543990763918722112077785242737503588153507032472528902214500050220205499758237554264115570462577324953859019905508062177395460920566468158970077904896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-171974892593207406922674831851691387647811069523379000967587614127357670235808752957365483909290637443443925012795729168456333891800 : Int) * 210889631972291756166336233355728212510764460521097417586706643500150660616499274712662792346711387731974861577059716524186532186382761699404476910233714688 + (51209926490356599367691644968989568394374975964536742759753329699532055363640412372246929842003044528249318371177038675164987565577030181884765625 : Int) * 494125226440255846504736999439491576117933815017848444043391111673713518583401363220773705589696794033878193719898988149790031453751) * (70296543990763918722112077785242737503588153507032472528902214500050220205499758237554264115570462577324953859019905508062177395460920566468158970077904896 : Int) = (-24465944961246167340965304357826084156355654106019206314835782049535512260893783659571984615745313591401748306132153255423575520343443110441558955651330925 : Int) * 494125226440255846504736999439491576117933815017848444043391111673713518583401363220773705589696794033878193719898988149790031453751 * 210889631972291756166336233355728212510764460521097417586706643500150660616499274712662792346711387731974861577059716524186532186382761699404476910233714688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082E0LogY) * q11EdgeS003G022082E0LogP6) / ((1 : Rat) - (q11EdgeS003G022082E0LogY ^ 2))))) = N3.frac (-24465944961246167340965304357826084156355654106019206314835782049535512260893783659571984615745313591401748306132153255423575520343443110441558955651330925) (70296543990763918722112077785242737503588153507032472528902214500050220205499758237554264115570462577324953859019905508062177395460920566468158970077904896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (70296543990763918722112077785242737503588153507032472528902214500050220205499758237554264115570462577324953859019905508062177395460920566468158970077904896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (776333579726 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (70296543990763918722112077785242737503588153507032472528902214500050220205499758237554264115570462577324953859019905508062177395460920566468158970077904896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-24465944961246167340965304357826084156355654106019206314835782049535512260893783659571984615745313591401748306132153255423575520343443110441558955651330925 : Int) * 776333579726 + (1 : Int) * 70296543990763918722112077785242737503588153507032472528902214500050220205499758237554264115570462577324953859019905508062177395460920566468158970077904896) * (70296543990763918722112077785242737503588153507032472528902214500050220205499758237554264115570462577324953859019905508062177395460920566468158970077904896 : Int) = (-24465944961155617935623885974525363459964239208939994778853097346668275958831887835137262605997045205553237154135073585745729387499631281775503622039499629 : Int) * 70296543990763918722112077785242737503588153507032472528902214500050220205499758237554264115570462577324953859019905508062177395460920566468158970077904896 * 776333579726 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082E0LogY) * q11EdgeS003G022082E0LogP6) / ((1 : Rat) - (q11EdgeS003G022082E0LogY ^ 2))))) + ((q11EdgeS003G022082E0LogUp - q11EdgeS003G022082E0LogDown) / q11EdgeS003G022082E0LogDown)) = N3.frac (-24465944961155617935623885974525363459964239208939994778853097346668275958831887835137262605997045205553237154135073585745729387499631281775503622039499629) (70296543990763918722112077785242737503588153507032472528902214500050220205499758237554264115570462577324953859019905508062177395460920566468158970077904896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G022082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (70296543990763918722112077785242737503588153507032472528902214500050220205499758237554264115570462577324953859019905508062177395460920566468158970077904896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (33520004268056830750518835919019097091478420976177440895510775804543600180387381666924602563653212822592236451635315660506333062868557246431426510848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-24465944961155617935623885974525363459964239208939994778853097346668275958831887835137262605997045205553237154135073585745729387499631281775503622039499629 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 70296543990763918722112077785242737503588153507032472528902214500050220205499758237554264115570462577324953859019905508062177395460920566468158970077904896) * (33520004268056830750518835919019097091478420976177440895510775804543600180387381666924602563653212822592236451635315660506333062868557246431426510848000000000000000000000 : Int) = (58036617684251266105696076448893230223708511668458974470548037095182271175823081060654189689162295235646688612565543524054522328982262438121427904900795067666546736558767 : Int) * 70296543990763918722112077785242737503588153507032472528902214500050220205499758237554264115570462577324953859019905508062177395460920566468158970077904896 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082E0LogY) * q11EdgeS003G022082E0LogP6) / ((1 : Rat) - (q11EdgeS003G022082E0LogY ^ 2))))) + ((q11EdgeS003G022082E0LogUp - q11EdgeS003G022082E0LogDown) / q11EdgeS003G022082E0LogDown)) + ((q11EdgeS003G022082E0LogK : Rat) * L2.hi)) = N3.frac (58036617684251266105696076448893230223708511668458974470548037095182271175823081060654189689162295235646688612565543524054522328982262438121427904900795067666546736558767) (33520004268056830750518835919019097091478420976177440895510775804543600180387381666924602563653212822592236451635315660506333062868557246431426510848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (100560012804170492251556507757057291274435262928532322686532327413630800541162145000773807690959638467776709354905946981518999188605671739294279532544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1903697131193 : Int) * 100560012804170492251556507757057291274435262928532322686532327413630800541162145000773807690959638467776709354905946981518999188605671739294279532544000000000000000000000 ≤ (174109853003786674714521451744864310910549100784083106285105914240377145063757543633677350468363807043262082129539086476845945596798343249878359012456590228148883835922419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2856401870942406826777538620597634836647618874677796419388838925372755440544999878582201242497803392304515720238032748574136870541875282035501245602481712593817141510144 rfl
  have hInt115 : (174109853003786674714521451744864310910549100784083106285105914240377145063757543633677350468363807043262082129539086476845945596798343249878359012456590228148883835922419 : Int) * 1099511627776 < ((1903697131193 : Int)+1) * 100560012804170492251556507757057291274435262928532322686532327413630800541162145000773807690959638467776709354905946981518999188605671739294279532544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97703610933228085424778969136459656437787644053854526267143488488258045100617145122191606448461835075472193634667914232944862318063796457258778286941518287406182858489855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082E0LogY) * q11EdgeS003G022082E0LogP6) / ((1 : Rat) - (q11EdgeS003G022082E0LogY ^ 2))))) + ((q11EdgeS003G022082E0LogK : Rat) * L2.lo))) = N3.frac (1903697131193) 1099511627776 := root129_rdn_cert (1903697131193 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (33520004268056830750518835919019097091478420976177440895510775804543600180387381666924602563653212822592236451635315660506333062868557246431426510848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1903697131729 : Int)-1) * 33520004268056830750518835919019097091478420976177440895510775804543600180387381666924602563653212822592236451635315660506333062868557246431426510848000000000000000000000 < (58036617684251266105696076448893230223708511668458974470548037095182271175823081060654189689162295235646688612565543524054522328982262438121427904900795067666546736558767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14390443802171994985017220592649048578112607224788386699776414423599474343107345302133904749388645727224949647577197351500424861037358922146035661292868294510552853512191 rfl
  have hInt119 : (58036617684251266105696076448893230223708511668458974470548037095182271175823081060654189689162295235646688612565543524054522328982262438121427904900795067666546736558767 : Int) * 1099511627776 ≤ (1903697131729 : Int) * 33520004268056830750518835919019097091478420976177440895510775804543600180387381666924602563653212822592236451635315660506333062868557246431426510848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19129560465884835765501615326370048513365813751389054195734361380944125837280036364790697814264567095367286804058118309005908201831198324285390849555131705489447146487808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082E0LogY) * q11EdgeS003G022082E0LogP6) / ((1 : Rat) - (q11EdgeS003G022082E0LogY ^ 2))))) + ((q11EdgeS003G022082E0LogUp - q11EdgeS003G022082E0LogDown) / q11EdgeS003G022082E0LogDown)) + ((q11EdgeS003G022082E0LogK : Rat) * L2.hi))) = N3.frac (1903697131729) 1099511627776 := root129_rup_cert (1903697131729 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G022082E0LogPositive.lo = N3.frac (1903697131193) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G022082E0LogPositive.hi = N3.frac (1903697131729) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1903697131193 : Int) * 1099511627776 = (1903697131193 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082E0LogY) * q11EdgeS003G022082E0LogP6) / ((1 : Rat) - (q11EdgeS003G022082E0LogY ^ 2))))) + ((q11EdgeS003G022082E0LogK : Rat) * L2.lo))) = q11EdgeS003G022082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1903697131729 : Int) * 1099511627776 = (1903697131729 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G022082E0LogY * q11EdgeS003G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082E0LogY) * q11EdgeS003G022082E0LogP6) / ((1 : Rat) - (q11EdgeS003G022082E0LogY ^ 2))))) + ((q11EdgeS003G022082E0LogUp - q11EdgeS003G022082E0LogDown) / q11EdgeS003G022082E0LogDown)) + ((q11EdgeS003G022082E0LogK : Rat) * L2.hi))) = q11EdgeS003G022082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G022082E0LogValue : QI := ⟨((1903697131193 : Rat) / 1099511627776), ((1903697131729 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G022082E0LogValue_exact : logI q11EdgeS003G022082E0LogArgument = q11EdgeS003G022082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G022082E0LogArgument q11EdgeS003G022082E0LogK q11EdgeS003G022082E0LogPositive q11EdgeS003G022082E0LogValue q11EdgeS003G022082E0LogK_exact q11EdgeS003G022082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082E0LogArgument = N3.frac (147101227691042217927467169977996355599501441) (26042205717066336838811277728069436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26042205717066336838811277728069436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26042205717066336838811277728069436024999999 rfl
  have hInt7 : (0 : Int) * 26042205717066336838811277728069436025000000 < (147101227691042217927467169977996355599501441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147101227691042217927467169977996355599501440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G022082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082E0LogPositive.lo = N3.frac (1903697131193) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G022082E0LogPositive.hi = N3.frac (1903697131729) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G022082E0LogValue.lo = N3.frac (1903697131193) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G022082E0LogValue.hi = N3.frac (1903697131729) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1903697131193 : Int) * 1099511627776 = (1903697131193 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G022082E0LogPositive.lo = q11EdgeS003G022082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1903697131729 : Int) * 1099511627776 = (1903697131729 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G022082E0LogPositive.hi = q11EdgeS003G022082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G022082E0AtanMagnitude : Rat := ((12016505901741412465729 : Rat) / 1644631753450000000000)
def q11EdgeS003G022082E0AtanReduced : Rat := ((1644631753450000000000 : Rat) / 12016505901741412465729)
def q11EdgeS003G022082E0AtanRatio : Rat := ((-5437978887941412465729 : Rat) / 49710655360415649862916)
def q11EdgeS003G022082E0AtanDown : Rat := ((-120278458925 : Rat) / 1099511627776)
def q11EdgeS003G022082E0AtanUp : Rat := ((-30069614731 : Rat) / 274877906944)
def q11EdgeS003G022082E0AtanIndex : Nat := 1
theorem q11EdgeS003G022082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G022082E0AtanArgument = q11EdgeS003G022082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G022082E0AtanArgument = N3.frac (12016505901741412465729) (1644631753450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (0 : Int) * 1644631753450000000000 ≤ (12016505901741412465729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12016505901741412465729 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G022082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G022082E0AtanMagnitude = N3.frac (12016505901741412465729) (1644631753450000000000) := rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12016505901741412465729 : Int) * 1644631753450000000000 = (12016505901741412465729 : Int) * 1644631753450000000000 := rfl
  have hBridge11 : q11EdgeS003G022082E0AtanArgument = q11EdgeS003G022082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G022082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G022082E0AtanMagnitude = q11EdgeS003G022082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G022082E0AtanMagnitude = N3.frac (12016505901741412465729) (1644631753450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (1 : Int) * 1644631753450000000000 < (12016505901741412465729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10371874148291412465728 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G022082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12016505901741412465729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12016505901741412465729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1644631753450000000000 * (12016505901741412465729 : Int) = (1644631753450000000000 : Int) * 1 * (12016505901741412465729 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G022082E0AtanMagnitude) = N3.frac (1644631753450000000000) (12016505901741412465729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G022082E0AtanReduced = N3.frac (1644631753450000000000) (12016505901741412465729) := rfl
  have hInt14 : (12016505901741412465729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12016505901741412465729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1644631753450000000000 : Int) * 12016505901741412465729 = (1644631753450000000000 : Int) * 12016505901741412465729 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G022082E0AtanMagnitude) = q11EdgeS003G022082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G022082E0AtanIndex_exact : atIdx q11EdgeS003G022082E0AtanReduced = q11EdgeS003G022082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G022082E0AtanReduced = N3.frac (1644631753450000000000) (12016505901741412465729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (12016505901741412465729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12016505901741412465728 rfl
  have hInt12 : (1 : Int) * 12016505901741412465729 ≤ (1644631753450000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1140548125858587534271 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G022082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (12016505901741412465729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12016505901741412465728 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1644631753450000000000 : Int) * 8 < (3 : Int) * 12016505901741412465729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22892463677624237397186 rfl
  have hBridge25 : q11EdgeS003G022082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G022082E0AtanIndex]
theorem q11EdgeS003G022082E0AtanRatio_exact : (q11EdgeS003G022082E0AtanReduced - (q11EdgeS003G022082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G022082E0AtanReduced * ((q11EdgeS003G022082E0AtanIndex : Rat) / 4)) = q11EdgeS003G022082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G022082E0AtanReduced = N3.frac (1644631753450000000000) (12016505901741412465729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G022082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G022082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G022082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G022082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12016505901741412465729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48066023606965649862916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1644631753450000000000 : Int) * 4 - (1 : Int) * 12016505901741412465729) * (48066023606965649862916 : Int) = (-5437978887941412465729 : Int) * 12016505901741412465729 * 4 := rfl
  have hBridge16 : (q11EdgeS003G022082E0AtanReduced - ((q11EdgeS003G022082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5437978887941412465729) (48066023606965649862916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12016505901741412465729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12016505901741412465729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1644631753450000000000 : Int) * (1 : Int) * (12016505901741412465729 : Int) = (411157938362500000000 : Int) * 12016505901741412465729 * 4 := rfl
  have hBridge22 : (q11EdgeS003G022082E0AtanReduced * ((q11EdgeS003G022082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (411157938362500000000) (12016505901741412465729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12016505901741412465729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12016505901741412465729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 12016505901741412465729 + (411157938362500000000 : Int) * 1) * (12016505901741412465729 : Int) = (12427663840103912465729 : Int) * 1 * 12016505901741412465729 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G022082E0AtanReduced * ((q11EdgeS003G022082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12427663840103912465729) (12016505901741412465729) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (48066023606965649862916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12016505901741412465729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49710655360415649862916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12427663840103912465729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5437978887941412465729 : Int) * 12016505901741412465729 * (49710655360415649862916 : Int) = (-5437978887941412465729 : Int) * 48066023606965649862916 * (12427663840103912465729 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082E0AtanReduced - ((q11EdgeS003G022082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082E0AtanReduced * ((q11EdgeS003G022082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5437978887941412465729) (49710655360415649862916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G022082E0AtanRatio = N3.frac (-5437978887941412465729) (49710655360415649862916) := rfl
  have hInt35 : (49710655360415649862916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (49710655360415649862916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5437978887941412465729 : Int) * 49710655360415649862916 = (-5437978887941412465729 : Int) * 49710655360415649862916 := rfl
  have hBridge38 : ((q11EdgeS003G022082E0AtanReduced - ((q11EdgeS003G022082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082E0AtanReduced * ((q11EdgeS003G022082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G022082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G022082E0AtanDown_exact : rdn q11EdgeS003G022082E0AtanRatio = q11EdgeS003G022082E0AtanDown := by
  have hBridge1 : q11EdgeS003G022082E0AtanRatio = N3.frac (-5437978887941412465729) (49710655360415649862916) := rfl
  have hInt2 : 0 < (49710655360415649862916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-120278458925 : Int) * 49710655360415649862916 ≤ (-5437978887941412465729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10600095049613382236596 rfl
  have hInt4 : (-5437978887941412465729 : Int) * 1099511627776 < ((-120278458925 : Int)+1) * 49710655360415649862916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39110560310802267626319 rfl
  have hBridge5 : (rdn q11EdgeS003G022082E0AtanRatio) = N3.frac (-120278458925) 1099511627776 := root129_rdn_cert (-120278458925 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082E0AtanDown = N3.frac (-120278458925) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120278458925 : Int) * 1099511627776 = (-120278458925 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G022082E0AtanRatio) = q11EdgeS003G022082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G022082E0AtanUp_exact : rup q11EdgeS003G022082E0AtanRatio = q11EdgeS003G022082E0AtanUp := by
  have hBridge1 : q11EdgeS003G022082E0AtanRatio = N3.frac (-5437978887941412465729) (49710655360415649862916) := rfl
  have hInt2 : 0 < (49710655360415649862916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-120278458924 : Int)-1) * 49710655360415649862916 < (-5437978887941412465729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10600095049613382236595 rfl
  have hInt4 : (-5437978887941412465729 : Int) * 1099511627776 ≤ (-120278458924 : Int) * 49710655360415649862916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39110560310802267626320 rfl
  have hBridge5 : (rup q11EdgeS003G022082E0AtanRatio) = N3.frac (-120278458924) 1099511627776 := root129_rup_cert (-120278458924 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082E0AtanUp = N3.frac (-30069614731) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120278458924 : Int) * 274877906944 = (-30069614731 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G022082E0AtanRatio) = q11EdgeS003G022082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G022082E0AtanH0 : Rat := ((1782411823396618902501795318456741875973899660405916676522963770221094178375239993600214374706885949588501184735884220085193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G022082E0AtanH1 : Rat := ((489900279569362682273770055226995083283007782783740502288730090615797930327279005483002911862854431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G022082E0AtanH2 : Rat := ((1214055486401703661284142074691888100836405527750685208395671808741702532893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G022082E0AtanH3 : Rat := ((143355162251683199971155733105078387494644758333999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G022082E0AtanH4 : Rat := ((13167981846628564712367311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G022082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082E0AtanP1 : Rat := ((14466907681372912155625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G022082E0AtanP2 : Rat := ((209291417861366569218238223187062884219140625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G022082E0AtanP3 : Rat := ((3027799620704031927168443551048196326413356672798230150353759765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G022082E0AtanP4 : Rat := ((43802897590421149398179686515563274322882885451048330487003757826602360676147613525390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G022082E0AtanP5 : Rat := ((633692475617254751216439303443839817692829935334043710902631518115503535177086014889749060418343448638916015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G022082E0AtanP6 : Rat := ((9167570543135479603592623074182871482298256882653850487338970947218543372141558025041386212247243079246285921682763159275054931640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G022082E0AtanH6_exact : hsum (-q11EdgeS003G022082E0AtanDown ^ 2) 6 0 = q11EdgeS003G022082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G022082E0AtanDown = N3.frac (-120278458925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120278458925 : Int) * (-120278458925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14466907681372912155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E0AtanDown ^ 2) = (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) := pow_two q11EdgeS003G022082E0AtanDown
  have hBridge8 : (q11EdgeS003G022082E0AtanDown ^ 2) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082E0AtanDown ^ 2)) = N3.frac (-14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G022082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G022082E0AtanH5_exact : hsum (-q11EdgeS003G022082E0AtanDown ^ 2) 5 1 = q11EdgeS003G022082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G022082E0AtanDown = N3.frac (-120278458925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120278458925 : Int) * (-120278458925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14466907681372912155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E0AtanDown ^ 2) = (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) := pow_two q11EdgeS003G022082E0AtanDown
  have hBridge8 : (q11EdgeS003G022082E0AtanDown ^ 2) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082E0AtanDown ^ 2)) = N3.frac (-14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14466907681372912155625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082E0AtanDown ^ 2)) * q11EdgeS003G022082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082E0AtanDown ^ 2)) * q11EdgeS003G022082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082E0AtanDown ^ 2)) * q11EdgeS003G022082E0AtanH6)) = q11EdgeS003G022082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082E0AtanDown ^ 2) 5 0 q11EdgeS003G022082E0AtanH6 q11EdgeS003G022082E0AtanH5 q11EdgeS003G022082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_24e98dfee94aea0e : q11EdgeS003G022082E0AtanH4 = N3.frac (13167981846628564712367311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G022082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E0AtanH4_exact : hsum (-q11EdgeS003G022082E0AtanDown ^ 2) 4 2 = q11EdgeS003G022082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G022082E0AtanDown = N3.frac (-120278458925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120278458925 : Int) * (-120278458925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14466907681372912155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E0AtanDown ^ 2) = (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) := pow_two q11EdgeS003G022082E0AtanDown
  have hBridge8 : (q11EdgeS003G022082E0AtanDown ^ 2) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082E0AtanDown ^ 2)) = N3.frac (-14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082E0AtanH4 = N3.frac (13167981846628564712367311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_24e98dfee94aea0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14466907681372912155625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14466907681372912155625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082E0AtanDown ^ 2)) * q11EdgeS003G022082E0AtanH5) = N3.frac (-14466907681372912155625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14466907681372912155625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13167981846628564712367311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082E0AtanDown ^ 2)) * q11EdgeS003G022082E0AtanH5)) = N3.frac (13167981846628564712367311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13167981846628564712367311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13167981846628564712367311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082E0AtanDown ^ 2)) * q11EdgeS003G022082E0AtanH5)) = q11EdgeS003G022082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082E0AtanDown ^ 2) 4 1 q11EdgeS003G022082E0AtanH5 q11EdgeS003G022082E0AtanH4 q11EdgeS003G022082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9b2971d382e2aaae : q11EdgeS003G022082E0AtanH3 = N3.frac (143355162251683199971155733105078387494644758333999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G022082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E0AtanH3_exact : hsum (-q11EdgeS003G022082E0AtanDown ^ 2) 3 3 = q11EdgeS003G022082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G022082E0AtanDown = N3.frac (-120278458925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120278458925 : Int) * (-120278458925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14466907681372912155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E0AtanDown ^ 2) = (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) := pow_two q11EdgeS003G022082E0AtanDown
  have hBridge8 : (q11EdgeS003G022082E0AtanDown ^ 2) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082E0AtanDown ^ 2)) = N3.frac (-14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082E0AtanH3 = N3.frac (143355162251683199971155733105078387494644758333999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b2971d382e2aaae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082E0AtanH4 = N3.frac (13167981846628564712367311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_24e98dfee94aea0e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14466907681372912155625 : Int) * (13167981846628564712367311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-190499977725169847287009333404804493041794774375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082E0AtanDown ^ 2)) * q11EdgeS003G022082E0AtanH4) = N3.frac (-190499977725169847287009333404804493041794774375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-190499977725169847287009333404804493041794774375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143355162251683199971155733105078387494644758333999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082E0AtanDown ^ 2)) * q11EdgeS003G022082E0AtanH4)) = N3.frac (143355162251683199971155733105078387494644758333999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143355162251683199971155733105078387494644758333999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143355162251683199971155733105078387494644758333999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082E0AtanDown ^ 2)) * q11EdgeS003G022082E0AtanH4)) = q11EdgeS003G022082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082E0AtanDown ^ 2) 3 2 q11EdgeS003G022082E0AtanH4 q11EdgeS003G022082E0AtanH3 q11EdgeS003G022082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b9cb99b425ba386e : q11EdgeS003G022082E0AtanH2 = N3.frac (1214055486401703661284142074691888100836405527750685208395671808741702532893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G022082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E0AtanH2_exact : hsum (-q11EdgeS003G022082E0AtanDown ^ 2) 2 4 = q11EdgeS003G022082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G022082E0AtanDown = N3.frac (-120278458925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120278458925 : Int) * (-120278458925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14466907681372912155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E0AtanDown ^ 2) = (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) := pow_two q11EdgeS003G022082E0AtanDown
  have hBridge8 : (q11EdgeS003G022082E0AtanDown ^ 2) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082E0AtanDown ^ 2)) = N3.frac (-14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082E0AtanH2 = N3.frac (1214055486401703661284142074691888100836405527750685208395671808741702532893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b9cb99b425ba386e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082E0AtanH3 = N3.frac (143355162251683199971155733105078387494644758333999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b2971d382e2aaae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14466907681372912155625 : Int) * (143355162251683199971155733105078387494644758333999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2073905897943335823416618664590886126408162556823745916520257750816594375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082E0AtanDown ^ 2)) * q11EdgeS003G022082E0AtanH3) = N3.frac (-2073905897943335823416618664590886126408162556823745916520257750816594375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2073905897943335823416618664590886126408162556823745916520257750816594375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214055486401703661284142074691888100836405527750685208395671808741702532893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082E0AtanDown ^ 2)) * q11EdgeS003G022082E0AtanH3)) = N3.frac (1214055486401703661284142074691888100836405527750685208395671808741702532893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214055486401703661284142074691888100836405527750685208395671808741702532893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214055486401703661284142074691888100836405527750685208395671808741702532893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082E0AtanDown ^ 2)) * q11EdgeS003G022082E0AtanH3)) = q11EdgeS003G022082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082E0AtanDown ^ 2) 2 3 q11EdgeS003G022082E0AtanH3 q11EdgeS003G022082E0AtanH2 q11EdgeS003G022082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c273e76ad6e607fd : q11EdgeS003G022082E0AtanH1 = N3.frac (489900279569362682273770055226995083283007782783740502288730090615797930327279005483002911862854431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G022082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E0AtanH1_exact : hsum (-q11EdgeS003G022082E0AtanDown ^ 2) 1 5 = q11EdgeS003G022082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G022082E0AtanDown = N3.frac (-120278458925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120278458925 : Int) * (-120278458925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14466907681372912155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E0AtanDown ^ 2) = (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) := pow_two q11EdgeS003G022082E0AtanDown
  have hBridge8 : (q11EdgeS003G022082E0AtanDown ^ 2) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082E0AtanDown ^ 2)) = N3.frac (-14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082E0AtanH1 = N3.frac (489900279569362682273770055226995083283007782783740502288730090615797930327279005483002911862854431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c273e76ad6e607fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082E0AtanH2 = N3.frac (1214055486401703661284142074691888100836405527750685208395671808741702532893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b9cb99b425ba386e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14466907681372912155625 : Int) * (1214055486401703661284142074691888100836405527750685208395671808741702532893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-3512725728367546759479958898171455190216961880646287569036520791134826328048961572301330219494625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082E0AtanDown ^ 2)) * q11EdgeS003G022082E0AtanH2) = N3.frac (-3512725728367546759479958898171455190216961880646287569036520791134826328048961572301330219494625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-3512725728367546759479958898171455190216961880646287569036520791134826328048961572301330219494625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (489900279569362682273770055226995083283007782783740502288730090615797930327279005483002911862854431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082E0AtanDown ^ 2)) * q11EdgeS003G022082E0AtanH2)) = N3.frac (489900279569362682273770055226995083283007782783740502288730090615797930327279005483002911862854431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (489900279569362682273770055226995083283007782783740502288730090615797930327279005483002911862854431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (489900279569362682273770055226995083283007782783740502288730090615797930327279005483002911862854431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082E0AtanDown ^ 2)) * q11EdgeS003G022082E0AtanH2)) = q11EdgeS003G022082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082E0AtanDown ^ 2) 1 4 q11EdgeS003G022082E0AtanH2 q11EdgeS003G022082E0AtanH1 q11EdgeS003G022082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_80071a508ece83f2 : q11EdgeS003G022082E0AtanH0 = N3.frac (1782411823396618902501795318456741875973899660405916676522963770221094178375239993600214374706885949588501184735884220085193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G022082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E0AtanH0_exact : hsum (-q11EdgeS003G022082E0AtanDown ^ 2) 0 6 = q11EdgeS003G022082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G022082E0AtanDown = N3.frac (-120278458925) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-120278458925 : Int) * (-120278458925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14466907681372912155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082E0AtanDown ^ 2) = (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) := pow_two q11EdgeS003G022082E0AtanDown
  have hBridge8 : (q11EdgeS003G022082E0AtanDown ^ 2) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082E0AtanDown ^ 2)) = N3.frac (-14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082E0AtanH0 = N3.frac (1782411823396618902501795318456741875973899660405916676522963770221094178375239993600214374706885949588501184735884220085193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_80071a508ece83f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082E0AtanH1 = N3.frac (489900279569362682273770055226995083283007782783740502288730090615797930327279005483002911862854431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c273e76ad6e607fd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14466907681372912155625 : Int) * (489900279569362682273770055226995083283007782783740502288730090615797930327279005483002911862854431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-7087342117608750129756667741345352936586454024735217868683163861574623682430954278129855116249567596579713441229792824375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082E0AtanDown ^ 2)) * q11EdgeS003G022082E0AtanH1) = N3.frac (-7087342117608750129756667741345352936586454024735217868683163861574623682430954278129855116249567596579713441229792824375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-7087342117608750129756667741345352936586454024735217868683163861574623682430954278129855116249567596579713441229792824375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1782411823396618902501795318456741875973899660405916676522963770221094178375239993600214374706885949588501184735884220085193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082E0AtanDown ^ 2)) * q11EdgeS003G022082E0AtanH1)) = N3.frac (1782411823396618902501795318456741875973899660405916676522963770221094178375239993600214374706885949588501184735884220085193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1782411823396618902501795318456741875973899660405916676522963770221094178375239993600214374706885949588501184735884220085193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1782411823396618902501795318456741875973899660405916676522963770221094178375239993600214374706885949588501184735884220085193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082E0AtanDown ^ 2)) * q11EdgeS003G022082E0AtanH1)) = q11EdgeS003G022082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082E0AtanDown ^ 2) 0 5 q11EdgeS003G022082E0AtanH1 q11EdgeS003G022082E0AtanH0 q11EdgeS003G022082E0AtanH1_exact hBridge33
theorem q11EdgeS003G022082E0AtanP0_exact : (q11EdgeS003G022082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G022082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G022082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_22833ce01c194978 : q11EdgeS003G022082E0AtanP1 = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G022082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E0AtanP1_exact : (q11EdgeS003G022082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G022082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G022082E0AtanP1 = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22833ce01c194978
  have hBridge2 : q11EdgeS003G022082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082E0AtanDown = N3.frac (-120278458925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120278458925 : Int) * (-120278458925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14466907681372912155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E0AtanDown ^ 2) = (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) := pow_two q11EdgeS003G022082E0AtanDown
  have hBridge10 : (q11EdgeS003G022082E0AtanDown ^ 2) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14466907681372912155625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14466907681372912155625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082E0AtanP0 * (q11EdgeS003G022082E0AtanDown ^ 2)) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14466907681372912155625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14466907681372912155625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082E0AtanP0 * (q11EdgeS003G022082E0AtanDown ^ 2)) = q11EdgeS003G022082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E0AtanDown ^ 2) 0 q11EdgeS003G022082E0AtanP0 q11EdgeS003G022082E0AtanP1 q11EdgeS003G022082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8081c8da24066551 : q11EdgeS003G022082E0AtanP2 = N3.frac (209291417861366569218238223187062884219140625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G022082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E0AtanP2_exact : (q11EdgeS003G022082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G022082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G022082E0AtanP2 = N3.frac (209291417861366569218238223187062884219140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8081c8da24066551
  have hBridge2 : q11EdgeS003G022082E0AtanP1 = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22833ce01c194978
  have hBridge3 : q11EdgeS003G022082E0AtanDown = N3.frac (-120278458925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120278458925 : Int) * (-120278458925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14466907681372912155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E0AtanDown ^ 2) = (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) := pow_two q11EdgeS003G022082E0AtanDown
  have hBridge10 : (q11EdgeS003G022082E0AtanDown ^ 2) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14466907681372912155625 : Int) * (14466907681372912155625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (209291417861366569218238223187062884219140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082E0AtanP1 * (q11EdgeS003G022082E0AtanDown ^ 2)) = N3.frac (209291417861366569218238223187062884219140625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (209291417861366569218238223187062884219140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (209291417861366569218238223187062884219140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082E0AtanP1 * (q11EdgeS003G022082E0AtanDown ^ 2)) = q11EdgeS003G022082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E0AtanDown ^ 2) 1 q11EdgeS003G022082E0AtanP1 q11EdgeS003G022082E0AtanP2 q11EdgeS003G022082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b279ed6205b97714 : q11EdgeS003G022082E0AtanP3 = N3.frac (3027799620704031927168443551048196326413356672798230150353759765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G022082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E0AtanP3_exact : (q11EdgeS003G022082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G022082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G022082E0AtanP3 = N3.frac (3027799620704031927168443551048196326413356672798230150353759765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b279ed6205b97714
  have hBridge2 : q11EdgeS003G022082E0AtanP2 = N3.frac (209291417861366569218238223187062884219140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8081c8da24066551
  have hBridge3 : q11EdgeS003G022082E0AtanDown = N3.frac (-120278458925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120278458925 : Int) * (-120278458925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14466907681372912155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E0AtanDown ^ 2) = (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) := pow_two q11EdgeS003G022082E0AtanDown
  have hBridge10 : (q11EdgeS003G022082E0AtanDown ^ 2) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (209291417861366569218238223187062884219140625 : Int) * (14466907681372912155625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3027799620704031927168443551048196326413356672798230150353759765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082E0AtanP2 * (q11EdgeS003G022082E0AtanDown ^ 2)) = N3.frac (3027799620704031927168443551048196326413356672798230150353759765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3027799620704031927168443551048196326413356672798230150353759765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3027799620704031927168443551048196326413356672798230150353759765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082E0AtanP2 * (q11EdgeS003G022082E0AtanDown ^ 2)) = q11EdgeS003G022082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E0AtanDown ^ 2) 2 q11EdgeS003G022082E0AtanP2 q11EdgeS003G022082E0AtanP3 q11EdgeS003G022082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8af72f5b078d16e8 : q11EdgeS003G022082E0AtanP4 = N3.frac (43802897590421149398179686515563274322882885451048330487003757826602360676147613525390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G022082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E0AtanP4_exact : (q11EdgeS003G022082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G022082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G022082E0AtanP4 = N3.frac (43802897590421149398179686515563274322882885451048330487003757826602360676147613525390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8af72f5b078d16e8
  have hBridge2 : q11EdgeS003G022082E0AtanP3 = N3.frac (3027799620704031927168443551048196326413356672798230150353759765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b279ed6205b97714
  have hBridge3 : q11EdgeS003G022082E0AtanDown = N3.frac (-120278458925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120278458925 : Int) * (-120278458925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14466907681372912155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E0AtanDown ^ 2) = (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) := pow_two q11EdgeS003G022082E0AtanDown
  have hBridge10 : (q11EdgeS003G022082E0AtanDown ^ 2) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3027799620704031927168443551048196326413356672798230150353759765625 : Int) * (14466907681372912155625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (43802897590421149398179686515563274322882885451048330487003757826602360676147613525390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082E0AtanP3 * (q11EdgeS003G022082E0AtanDown ^ 2)) = N3.frac (43802897590421149398179686515563274322882885451048330487003757826602360676147613525390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43802897590421149398179686515563274322882885451048330487003757826602360676147613525390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (43802897590421149398179686515563274322882885451048330487003757826602360676147613525390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082E0AtanP3 * (q11EdgeS003G022082E0AtanDown ^ 2)) = q11EdgeS003G022082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E0AtanDown ^ 2) 3 q11EdgeS003G022082E0AtanP3 q11EdgeS003G022082E0AtanP4 q11EdgeS003G022082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7405409afe17ba61 : q11EdgeS003G022082E0AtanP5 = N3.frac (633692475617254751216439303443839817692829935334043710902631518115503535177086014889749060418343448638916015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G022082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E0AtanP5_exact : (q11EdgeS003G022082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G022082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G022082E0AtanP5 = N3.frac (633692475617254751216439303443839817692829935334043710902631518115503535177086014889749060418343448638916015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7405409afe17ba61
  have hBridge2 : q11EdgeS003G022082E0AtanP4 = N3.frac (43802897590421149398179686515563274322882885451048330487003757826602360676147613525390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8af72f5b078d16e8
  have hBridge3 : q11EdgeS003G022082E0AtanDown = N3.frac (-120278458925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120278458925 : Int) * (-120278458925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14466907681372912155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E0AtanDown ^ 2) = (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) := pow_two q11EdgeS003G022082E0AtanDown
  have hBridge10 : (q11EdgeS003G022082E0AtanDown ^ 2) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43802897590421149398179686515563274322882885451048330487003757826602360676147613525390625 : Int) * (14466907681372912155625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (633692475617254751216439303443839817692829935334043710902631518115503535177086014889749060418343448638916015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082E0AtanP4 * (q11EdgeS003G022082E0AtanDown ^ 2)) = N3.frac (633692475617254751216439303443839817692829935334043710902631518115503535177086014889749060418343448638916015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (633692475617254751216439303443839817692829935334043710902631518115503535177086014889749060418343448638916015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (633692475617254751216439303443839817692829935334043710902631518115503535177086014889749060418343448638916015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082E0AtanP4 * (q11EdgeS003G022082E0AtanDown ^ 2)) = q11EdgeS003G022082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E0AtanDown ^ 2) 4 q11EdgeS003G022082E0AtanP4 q11EdgeS003G022082E0AtanP5 q11EdgeS003G022082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f2f0d34af77b52d3 : q11EdgeS003G022082E0AtanP6 = N3.frac (9167570543135479603592623074182871482298256882653850487338970947218543372141558025041386212247243079246285921682763159275054931640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G022082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E0AtanP6_exact : (q11EdgeS003G022082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G022082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G022082E0AtanP6 = N3.frac (9167570543135479603592623074182871482298256882653850487338970947218543372141558025041386212247243079246285921682763159275054931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f2f0d34af77b52d3
  have hBridge2 : q11EdgeS003G022082E0AtanP5 = N3.frac (633692475617254751216439303443839817692829935334043710902631518115503535177086014889749060418343448638916015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7405409afe17ba61
  have hBridge3 : q11EdgeS003G022082E0AtanDown = N3.frac (-120278458925) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-120278458925 : Int) * (-120278458925 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14466907681372912155625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082E0AtanDown ^ 2) = (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanDown) := pow_two q11EdgeS003G022082E0AtanDown
  have hBridge10 : (q11EdgeS003G022082E0AtanDown ^ 2) = N3.frac (14466907681372912155625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (633692475617254751216439303443839817692829935334043710902631518115503535177086014889749060418343448638916015625 : Int) * (14466907681372912155625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9167570543135479603592623074182871482298256882653850487338970947218543372141558025041386212247243079246285921682763159275054931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082E0AtanP5 * (q11EdgeS003G022082E0AtanDown ^ 2)) = N3.frac (9167570543135479603592623074182871482298256882653850487338970947218543372141558025041386212247243079246285921682763159275054931640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9167570543135479603592623074182871482298256882653850487338970947218543372141558025041386212247243079246285921682763159275054931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9167570543135479603592623074182871482298256882653850487338970947218543372141558025041386212247243079246285921682763159275054931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082E0AtanP5 * (q11EdgeS003G022082E0AtanDown ^ 2)) = q11EdgeS003G022082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082E0AtanDown ^ 2) 5 q11EdgeS003G022082E0AtanP5 q11EdgeS003G022082E0AtanP6 q11EdgeS003G022082E0AtanP5_exact hBridge19
def q11EdgeS003G022082E0AtanSeries : QI := ⟨((-3369294048298243697533603990822196840070548916369534523494830014799148325424092026032406284930545216312488910615026538103205854782234860057879121128708387277825 : Rat) / (9009 * 2 ^ 520)), ((-3369294048268591576341585035645923736260092780255611682477048989435701574948444315675368555763467562562754501323756518999963865086760521297646189509047593300991 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G022082E0AtanShifted : QI := ⟨((2005602847271262860493809261969044371330770432510167735812105683199200145774018400035496726477353898631599771107973683016131797406326260762284821267314534289412950678266565899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2005602847285402093727196215941093019560716607328610610964770520074370752820566495576897773090239916012937198768910545574988977126632747755258799123736119954611028557635660533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G022082E0AtanPositive : QI := ⟨((21155770131175094836245772411924305437368716206603315946923011806598246401364135157031708174609647435473739627228942548835240238333099347651844972854878824188873891174510351627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21155770131189234069552884305862694940866034446368558423981475963955421935131820682411054394652057735517435505544289587773528263396668806344124046371855113619115560816511167221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G022082E0AtanValue : QI := ⟨((1577554031539 : Rat) / 1099511627776), ((1577554031541 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_35ed4a5b9246c33e : q11EdgeS003G022082E0AtanSeries.lo = N3.frac (-3369294048298243697533603990822196840070548916369534523494830014799148325424092026032406284930545216312488910615026538103205854782234860057879121128708387277825) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e1322e23f73a0c7 : q11EdgeS003G022082E0AtanSeries.hi = N3.frac (-3369294048268591576341585035645923736260092780255611682477048989435701574948444315675368555763467562562754501323756518999963865086760521297646189509047593300991) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E0AtanSeries_exact : atser q11EdgeS003G022082E0AtanRatio = q11EdgeS003G022082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G022082E0AtanRatio q11EdgeS003G022082E0AtanDown q11EdgeS003G022082E0AtanUp q11EdgeS003G022082E0AtanH0 q11EdgeS003G022082E0AtanP6 q11EdgeS003G022082E0AtanSeries
    q11EdgeS003G022082E0AtanDown_exact q11EdgeS003G022082E0AtanUp_exact q11EdgeS003G022082E0AtanH0_exact q11EdgeS003G022082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082E0AtanDown = N3.frac (-120278458925) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G022082E0AtanUp = N3.frac (-30069614731) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G022082E0AtanH0 = N3.frac (1782411823396618902501795318456741875973899660405916676522963770221094178375239993600214374706885949588501184735884220085193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_80071a508ece83f2
  have hBridge7 : q11EdgeS003G022082E0AtanP6 = N3.frac (9167570543135479603592623074182871482298256882653850487338970947218543372141558025041386212247243079246285921682763159275054931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f2f0d34af77b52d3
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-120278458925 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120278458924 rfl
  have hBridge11 : q11EdgeS003G022082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-120278458925 : Int) * (1782411823396618902501795318456741875973899660405916676522963770221094178375239993600214374706885949588501184735884220085193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-214385747287844580648440767949756522118654134676204497804139809655801014302262926807260647539376740602240160400568887139072546251197525 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanH0) = N3.frac (-214385747287844580648440767949756522118654134676204497804139809655801014302262926807260647539376740602240160400568887139072546251197525) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G022082E0AtanDown) = N3.frac (120278458925) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-120278458925) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (120278458925 : Int) * (9167570543135479603592623074182871482298256882653850487338970947218543372141558025041386212247243079246285921682763159275054931640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1102661257014560724210890596861111735522164755059379700834491649626793911984459376200444492954841358651614921189925995533367927372455596923828125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G022082E0AtanDown) * q11EdgeS003G022082E0AtanP6) = N3.frac (1102661257014560724210890596861111735522164755059379700834491649626793911984459376200444492954841358651614921189925995533367927372455596923828125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1102661257014560724210890596861111735522164755059379700834491649626793911984459376200444492954841358651614921189925995533367927372455596923828125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1102661257014560724210890596861111735522164755059379700834491649626793911984459376200444492954841358651614921189925995533367927372455596923828125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G022082E0AtanDown) * q11EdgeS003G022082E0AtanP6) / (13 : Rat)) = N3.frac (1102661257014560724210890596861111735522164755059379700834491649626793911984459376200444492954841358651614921189925995533367927372455596923828125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-214385747287844580648440767949756522118654134676204497804139809655801014302262926807260647539376740602240160400568887139072546251197525 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1102661257014560724210890596861111735522164755059379700834491649626793911984459376200444492954841358651614921189925995533367927372455596923828125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3369294048298243697533603990822196840070548916369534523494830014799148325424092026032406284930545216312488910615026538103205854782234860057879121128708387277825 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanH0) - (((-q11EdgeS003G022082E0AtanDown) * q11EdgeS003G022082E0AtanP6) / (13 : Rat))) = N3.frac (-3369294048298243697533603990822196840070548916369534523494830014799148325424092026032406284930545216312488910615026538103205854782234860057879121128708387277825) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-214385747287844580648440767949756522118654134676204497804139809655801014302262926807260647539376740602240160400568887139072546251197525 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1102661257014560724210890596861111735522164755059379700834491649626793911984459376200444492954841358651614921189925995533367927372455596923828125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3369294048296715409031381809658440545703299415504100803144317714533791719997709289670395824235131400245253500491935399822436617352425612110540897671371961496575 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanH0) + (((-q11EdgeS003G022082E0AtanDown) * q11EdgeS003G022082E0AtanP6) / (13 : Rat))) = N3.frac (-3369294048296715409031381809658440545703299415504100803144317714533791719997709289670395824235131400245253500491935399822436617352425612110540897671371961496575) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-30069614731 : Int) * 1099511627776 - (-120278458925 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G022082E0AtanUp - q11EdgeS003G022082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-3369294048296715409031381809658440545703299415504100803144317714533791719997709289670395824235131400245253500491935399822436617352425612110540897671371961496575 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3369294048268591576341585035645923736260092780255611682477048989435701574948444315675368555763467562562754501323756518999963865086760521297646189509047593300991 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanH0) + (((-q11EdgeS003G022082E0AtanDown) * q11EdgeS003G022082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G022082E0AtanUp - q11EdgeS003G022082E0AtanDown)) = N3.frac (-3369294048268591576341585035645923736260092780255611682477048989435701574948444315675368555763467562562754501323756518999963865086760521297646189509047593300991) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G022082E0AtanSeries.lo = N3.frac (-3369294048298243697533603990822196840070548916369534523494830014799148325424092026032406284930545216312488910615026538103205854782234860057879121128708387277825) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35ed4a5b9246c33e
  have hBridge53 : q11EdgeS003G022082E0AtanSeries.hi = N3.frac (-3369294048268591576341585035645923736260092780255611682477048989435701574948444315675368555763467562562754501323756518999963865086760521297646189509047593300991) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e1322e23f73a0c7
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-3369294048298243697533603990822196840070548916369534523494830014799148325424092026032406284930545216312488910615026538103205854782234860057879121128708387277825 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3369294048298243697533603990822196840070548916369534523494830014799148325424092026032406284930545216312488910615026538103205854782234860057879121128708387277825 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanH0) - (((-q11EdgeS003G022082E0AtanDown) * q11EdgeS003G022082E0AtanP6) / (13 : Rat))) = q11EdgeS003G022082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-3369294048268591576341585035645923736260092780255611682477048989435701574948444315675368555763467562562754501323756518999963865086760521297646189509047593300991 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3369294048268591576341585035645923736260092780255611682477048989435701574948444315675368555763467562562754501323756518999963865086760521297646189509047593300991 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G022082E0AtanDown * q11EdgeS003G022082E0AtanH0) + (((-q11EdgeS003G022082E0AtanDown) * q11EdgeS003G022082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G022082E0AtanUp - q11EdgeS003G022082E0AtanDown)) = q11EdgeS003G022082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b9a1c22fba81c5d7 : q11EdgeS003G022082E0AtanShifted.lo = N3.frac (2005602847271262860493809261969044371330770432510167735812105683199200145774018400035496726477353898631599771107973683016131797406326260762284821267314534289412950678266565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52a1594e328fc360 : q11EdgeS003G022082E0AtanShifted.hi = N3.frac (2005602847285402093727196215941093019560716607328610610964770520074370752820566495576897773090239916012937198768910545574988977126632747755258799123736119954611028557635660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E0AtanShifted_exact : atanS q11EdgeS003G022082E0AtanReduced = q11EdgeS003G022082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G022082E0AtanReduced q11EdgeS003G022082E0AtanRatio q11EdgeS003G022082E0AtanIndex q11EdgeS003G022082E0AtanSeries q11EdgeS003G022082E0AtanShifted
    q11EdgeS003G022082E0AtanIndex_exact q11EdgeS003G022082E0AtanRatio_exact q11EdgeS003G022082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G022082E0AtanSeries.lo = N3.frac (-3369294048298243697533603990822196840070548916369534523494830014799148325424092026032406284930545216312488910615026538103205854782234860057879121128708387277825) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35ed4a5b9246c33e
  have hBridge9 : q11EdgeS003G022082E0AtanSeries.hi = N3.frac (-3369294048268591576341585035645923736260092780255611682477048989435701574948444315675368555763467562562754501323756518999963865086760521297646189509047593300991) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e1322e23f73a0c7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3369294048298243697533603990822196840070548916369534523494830014799148325424092026032406284930545216312488910615026538103205854782234860057879121128708387277825 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2005602847271262860493809261969044371330770432510167735812105683199200145774018400035496726477353898631599771107973683016131797406326260762284821267314534289412950678266565899 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G022082E0AtanSeries.lo) = N3.frac (2005602847271262860493809261969044371330770432510167735812105683199200145774018400035496726477353898631599771107973683016131797406326260762284821267314534289412950678266565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3369294048268591576341585035645923736260092780255611682477048989435701574948444315675368555763467562562754501323756518999963865086760521297646189509047593300991 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2005602847285402093727196215941093019560716607328610610964770520074370752820566495576897773090239916012937198768910545574988977126632747755258799123736119954611028557635660533 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G022082E0AtanSeries.hi) = N3.frac (2005602847285402093727196215941093019560716607328610610964770520074370752820566495576897773090239916012937198768910545574988977126632747755258799123736119954611028557635660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G022082E0AtanShifted.lo = N3.frac (2005602847271262860493809261969044371330770432510167735812105683199200145774018400035496726477353898631599771107973683016131797406326260762284821267314534289412950678266565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9a1c22fba81c5d7
  have hBridge21 : q11EdgeS003G022082E0AtanShifted.hi = N3.frac (2005602847285402093727196215941093019560716607328610610964770520074370752820566495576897773090239916012937198768910545574988977126632747755258799123736119954611028557635660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52a1594e328fc360
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2005602847271262860493809261969044371330770432510167735812105683199200145774018400035496726477353898631599771107973683016131797406326260762284821267314534289412950678266565899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2005602847271262860493809261969044371330770432510167735812105683199200145774018400035496726477353898631599771107973683016131797406326260762284821267314534289412950678266565899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G022082E0AtanSeries.lo) = q11EdgeS003G022082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2005602847285402093727196215941093019560716607328610610964770520074370752820566495576897773090239916012937198768910545574988977126632747755258799123736119954611028557635660533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2005602847285402093727196215941093019560716607328610610964770520074370752820566495576897773090239916012937198768910545574988977126632747755258799123736119954611028557635660533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G022082E0AtanSeries.hi) = q11EdgeS003G022082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G022082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2553c058109e34d9 : q11EdgeS003G022082E0AtanPositive.lo = N3.frac (21155770131175094836245772411924305437368716206603315946923011806598246401364135157031708174609647435473739627228942548835240238333099347651844972854878824188873891174510351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e8a37e89e48cde5 : q11EdgeS003G022082E0AtanPositive.hi = N3.frac (21155770131189234069552884305862694940866034446368558423981475963955421935131820682411054394652057735517435505544289587773528263396668806344124046371855113619115560816511167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G022082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082E0AtanPositive_exact : atanP q11EdgeS003G022082E0AtanMagnitude = q11EdgeS003G022082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G022082E0AtanMagnitude q11EdgeS003G022082E0AtanReduced q11EdgeS003G022082E0AtanShifted q11EdgeS003G022082E0AtanPositive
    q11EdgeS003G022082E0AtanReduced_exact q11EdgeS003G022082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082E0AtanMagnitude = N3.frac (12016505901741412465729) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (1 : Int) * 1644631753450000000000 < (12016505901741412465729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10371874148291412465728 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G022082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G022082E0AtanShifted.lo = N3.frac (2005602847271262860493809261969044371330770432510167735812105683199200145774018400035496726477353898631599771107973683016131797406326260762284821267314534289412950678266565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9a1c22fba81c5d7
  have hBridge24 : q11EdgeS003G022082E0AtanShifted.hi = N3.frac (2005602847285402093727196215941093019560716607328610610964770520074370752820566495576897773090239916012937198768910545574988977126632747755258799123736119954611028557635660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52a1594e328fc360
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2005602847285402093727196215941093019560716607328610610964770520074370752820566495576897773090239916012937198768910545574988977126632747755258799123736119954611028557635660533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21155770131175094836245772411924305437368716206603315946923011806598246401364135157031708174609647435473739627228942548835240238333099347651844972854878824188873891174510351627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082E0AtanShifted.hi) = N3.frac (21155770131175094836245772411924305437368716206603315946923011806598246401364135157031708174609647435473739627228942548835240238333099347651844972854878824188873891174510351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2005602847271262860493809261969044371330770432510167735812105683199200145774018400035496726477353898631599771107973683016131797406326260762284821267314534289412950678266565899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21155770131189234069552884305862694940866034446368558423981475963955421935131820682411054394652057735517435505544289587773528263396668806344124046371855113619115560816511167221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082E0AtanShifted.lo) = N3.frac (21155770131189234069552884305862694940866034446368558423981475963955421935131820682411054394652057735517435505544289587773528263396668806344124046371855113619115560816511167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G022082E0AtanPositive.lo = N3.frac (21155770131175094836245772411924305437368716206603315946923011806598246401364135157031708174609647435473739627228942548835240238333099347651844972854878824188873891174510351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2553c058109e34d9
  have hBridge46 : q11EdgeS003G022082E0AtanPositive.hi = N3.frac (21155770131189234069552884305862694940866034446368558423981475963955421935131820682411054394652057735517435505544289587773528263396668806344124046371855113619115560816511167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e8a37e89e48cde5
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21155770131175094836245772411924305437368716206603315946923011806598246401364135157031708174609647435473739627228942548835240238333099347651844972854878824188873891174510351627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21155770131175094836245772411924305437368716206603315946923011806598246401364135157031708174609647435473739627228942548835240238333099347651844972854878824188873891174510351627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082E0AtanShifted.hi) = q11EdgeS003G022082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21155770131189234069552884305862694940866034446368558423981475963955421935131820682411054394652057735517435505544289587773528263396668806344124046371855113619115560816511167221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21155770131189234069552884305862694940866034446368558423981475963955421935131820682411054394652057735517435505544289587773528263396668806344124046371855113619115560816511167221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082E0AtanShifted.lo) = q11EdgeS003G022082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G022082E0AtanValue_exact : atanI q11EdgeS003G022082E0AtanArgument = q11EdgeS003G022082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G022082E0AtanArgument q11EdgeS003G022082E0AtanMagnitude q11EdgeS003G022082E0AtanPositive q11EdgeS003G022082E0AtanValue
    q11EdgeS003G022082E0AtanMagnitude_exact q11EdgeS003G022082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082E0AtanArgument = N3.frac (12016505901741412465729) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (0 : Int) * 1644631753450000000000 ≤ (12016505901741412465729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12016505901741412465729 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G022082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082E0AtanPositive.lo = N3.frac (21155770131175094836245772411924305437368716206603315946923011806598246401364135157031708174609647435473739627228942548835240238333099347651844972854878824188873891174510351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2553c058109e34d9
  have hBridge10 : q11EdgeS003G022082E0AtanPositive.hi = N3.frac (21155770131189234069552884305862694940866034446368558423981475963955421935131820682411054394652057735517435505544289587773528263396668806344124046371855113619115560816511167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e8a37e89e48cde5
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1577554031539 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21155770131175094836245772411924305437368716206603315946923011806598246401364135157031708174609647435473739627228942548835240238333099347651844972854878824188873891174510351627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8856929294140424887115555536687628487090066602415360320672441352499472434287997152745769667355258133429006629738306466814820316927708389957844012404183465672957197164899991552 rfl
  have hInt13 : (21155770131175094836245772411924305437368716206603315946923011806598246401364135157031708174609647435473739627228942548835240238333099347651844972854878824188873891174510351627 : Int) * 1099511627776 < ((1577554031539 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5888058699127746166358857452672291894069797493985625023555044615089562251616859379725920463526777142457162438914287873046198815183232363050874340122160726327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G022082E0AtanPositive.lo) = N3.frac (1577554031539) 1099511627776 := root129_rdn_cert (1577554031539 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1577554031541 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21155770131189234069552884305862694940866034446368558423981475963955421935131820682411054394652057735517435505544289587773528263396668806344124046371855113619115560816511167221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9658192729879488055210052993576530760907010563904636950785232751580003986301862909777304291985841951152080986464433375327342588403724042860898820919361062813317128443444330495 rfl
  have hInt17 : (21155770131189234069552884305862694940866034446368558423981475963955421935131820682411054394652057735517435505544289587773528263396668806344124046371855113619115560816511167221 : Int) * 1099511627776 ≤ (1577554031541 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5086795263388682998264359995783389620252853532496348393442253216009030699602993622694385838896193324734088082188160964533676543707216710147819531606983129186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G022082E0AtanPositive.hi) = N3.frac (1577554031541) 1099511627776 := root129_rup_cert (1577554031541 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G022082E0AtanValue.lo = N3.frac (1577554031539) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G022082E0AtanValue.hi = N3.frac (1577554031541) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1577554031539 : Int) * 1099511627776 = (1577554031539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G022082E0AtanPositive.lo) = q11EdgeS003G022082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1577554031541 : Int) * 1099511627776 = (1577554031541 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G022082E0AtanPositive.hi) = q11EdgeS003G022082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G022082E0 : EV := ⟨⟨((40176183285 : Rat) / 274877906944), ((160704733773 : Rat) / 1099511627776)⟩, ⟨((1903697131193 : Rat) / 2199023255552), ((1903697131729 : Rat) / 2199023255552)⟩, ⟨((1577554031539 : Rat) / 1099511627776), ((1577554031541 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G022082E0AtU_exact : edge q11EdgeS003G022082E0U q11EdgeS003G022082Y = q11EdgeS003G022082E0 := by
  refine q11Edge082_exact q11EdgeS003G022082E0U q11EdgeS003G022082Y q11EdgeS003G022082E0LogArgument q11EdgeS003G022082E0AtanArgument q11EdgeS003G022082E0LogValue q11EdgeS003G022082E0AtanValue q11EdgeS003G022082E0
    q11EdgeS003G022082E0LogArgument_exact q11EdgeS003G022082E0AtanArgument_exact q11EdgeS003G022082E0LogValue_exact q11EdgeS003G022082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082E0U = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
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
  have hInt18 : (0 : Int) * 5103156446461967605000 ≤ (12016505901741412465729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12016505901741412465729 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G022082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1020631289292393521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020631289292393520 rfl
  have hInt22 : (0 : Int) * 1020631289292393521 ≤ (328926350690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328926350690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G022082E0LogValue.lo = N3.frac (1903697131193) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G022082E0LogValue.hi = N3.frac (1903697131729) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1903697131193 : Int) * (2199023255552 : Int) = (1903697131193 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E0LogValue.lo) = N3.frac (1903697131193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1903697131729 : Int) * (2199023255552 : Int) = (1903697131729 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E0LogValue.hi) = N3.frac (1903697131729) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G022082E0AtanValue.lo = N3.frac (1577554031539) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G022082E0AtanValue.hi = N3.frac (1577554031541) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1903697131193 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-295326124359 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E0LogValue.lo) - (1 : Rat)) = N3.frac (-295326124359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12016505901741412465729 : Int) * (-295326124359 : Int) * (11221959702489971594898660392960000 : Int) = (-3548788116298341812514195479592711 : Int) * 5103156446461967605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3548788116298341812514195479592711) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (328926350690000000 : Int) * (1577554031539 : Int) * (8767156017570290308514578432 : Int) = (4053899145393909643843046875 : Int) * 1020631289292393521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G022082Y * q11EdgeS003G022082E0AtanValue.lo) = N3.frac (4053899145393909643843046875) (8767156017570290308514578432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3548788116298341812514195479592711 : Int) * 8767156017570290308514578432 + (4053899145393909643843046875 : Int) * 11221959702489971594898660392960000) * (11221959702489971594898660392960000 : Int) = (1640202789805862531604904520407289 : Int) * 11221959702489971594898660392960000 * 8767156017570290308514578432 := rfl
  have hBridge57 : ((q11EdgeS003G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082E0AtanValue.lo)) = N3.frac (1640202789805862531604904520407289) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1903697131729 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-295326123823 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E0LogValue.hi) - (1 : Rat)) = N3.frac (-295326123823) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12016505901741412465729 : Int) * (-295326123823 : Int) * (11221959702489971594898660392960000 : Int) = (-3548788109857494649180798397961967 : Int) * 5103156446461967605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3548788109857494649180798397961967) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (328926350690000000 : Int) * (1577554031541 : Int) * (8767156017570290308514578432 : Int) = (4053899145399049118072578125 : Int) * 1020631289292393521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G022082Y * q11EdgeS003G022082E0AtanValue.hi) = N3.frac (4053899145399049118072578125) (8767156017570290308514578432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3548788109857494649180798397961967 : Int) * 8767156017570290308514578432 + (4053899145399049118072578125 : Int) * 11221959702489971594898660392960000) * (11221959702489971594898660392960000 : Int) = (1640202796253288221952101602038033 : Int) * 11221959702489971594898660392960000 * 8767156017570290308514578432 := rfl
  have hBridge77 : ((q11EdgeS003G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082E0AtanValue.hi)) = N3.frac (1640202796253288221952101602038033) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11221959702489971594898660392960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (160704733140 : Int) * 11221959702489971594898660392960000 ≤ (1640202789805862531604904520407289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5695612468227411143954604190859264 rfl
  have hInt80 : (1640202789805862531604904520407289 : Int) * 1099511627776 < ((160704733140 : Int)+1) * 11221959702489971594898660392960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5526347234262560450944056202100735 rfl
  have hBridge81 : (rdn ((q11EdgeS003G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082E0AtanValue.lo))) = N3.frac (160704733140) 1099511627776 := root129_rdn_cert (160704733140 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11221959702489971594898660392960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((160704733773 : Int)-1) * 11221959702489971594898660392960000 < (1640202796253288221952101602038033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2436596253012556990897319846084607 rfl
  have hInt84 : (1640202796253288221952101602038033 : Int) * 1099511627776 ≤ (160704733773 : Int) * 11221959702489971594898660392960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8785363449477414604001340546875392 rfl
  have hBridge85 : (rup ((q11EdgeS003G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082E0AtanValue.hi))) = N3.frac (160704733773) 1099511627776 := root129_rup_cert (160704733773 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G022082E0.g.lo = N3.frac (40176183285) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (160704733140 : Int) * 274877906944 = (40176183285 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082E0AtanValue.lo))) = q11EdgeS003G022082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G022082E0.g.hi = N3.frac (160704733773) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (160704733773 : Int) * 1099511627776 = (160704733773 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082E0AtanValue.hi))) = q11EdgeS003G022082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G022082E0.l.lo = N3.frac (1903697131193) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1903697131193 : Int) * 2199023255552 = (1903697131193 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E0LogValue.lo) = q11EdgeS003G022082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G022082E0.l.hi = N3.frac (1903697131729) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1903697131729 : Int) * 2199023255552 = (1903697131729 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082E0LogValue.hi) = q11EdgeS003G022082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G022082E0.a.lo = N3.frac (1577554031539) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1577554031539 : Int) * 1099511627776 = (1577554031539 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G022082E0AtanValue.lo = q11EdgeS003G022082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G022082E0.a.hi = N3.frac (1577554031541) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1577554031541 : Int) * 1099511627776 = (1577554031541 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G022082E0AtanValue.hi = q11EdgeS003G022082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G022082E0_exact : edge (q11EdgeS003G022082X) q11EdgeS003G022082Y = q11EdgeS003G022082E0 := by
  rw [q11EdgeS003G022082E0U_exact]
  exact q11EdgeS003G022082E0AtU_exact

end Li2Lean.P0.Q11Data
end
