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
def q11EdgeS003G022082P04U : Rat := ((8189138566894936761979 : Rat) / 5103156446461967605000)
def q11EdgeS003G022082P04LogArgument : Rat := ((69766804072262080247010194572169457299996441 : Rat) / 26042205717066336838811277728069436025000000)
def q11EdgeS003G022082P04AtanArgument : Rat := ((8189138566894936761979 : Rat) / 1644631753450000000000)
theorem q11EdgeS003G022082P04U_exact : q11EdgeS003G022082X - pinnedEdge 4 = q11EdgeS003G022082P04U := by
  have hBridge1 : q11EdgeS003G022082X = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12016505901741412465729 : Int) * 32 - (24 : Int) * 5103156446461967605000) * (5103156446461967605000 : Int) = (8189138566894936761979 : Int) * 5103156446461967605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G022082X - pinnedEdge 4) = N3.frac (8189138566894936761979) (5103156446461967605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G022082P04U = N3.frac (8189138566894936761979) (5103156446461967605000) := rfl
  have hInt9 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8189138566894936761979 : Int) * 5103156446461967605000 = (8189138566894936761979 : Int) * 5103156446461967605000 := rfl
  have hBridge12 : (q11EdgeS003G022082X - pinnedEdge 4) = q11EdgeS003G022082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G022082P04LogArgument_exact : q11EdgeS003G022082P04U ^ 2 + q11EdgeS003G022082Y ^ 2 = q11EdgeS003G022082P04LogArgument := by
  have hBridge1 : q11EdgeS003G022082P04U = N3.frac (8189138566894936761979) (5103156446461967605000) := rfl
  have hInt2 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8189138566894936761979 : Int) * (8189138566894936761979 : Int) * (26042205717066336838811277728069436025000000 : Int) = (67061990467806058660107694572169457299996441 : Int) * 5103156446461967605000 * 5103156446461967605000 := rfl
  have hBridge6 : (q11EdgeS003G022082P04U * q11EdgeS003G022082P04U) = N3.frac (67061990467806058660107694572169457299996441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P04U ^ 2) = (q11EdgeS003G022082P04U * q11EdgeS003G022082P04U) := pow_two q11EdgeS003G022082P04U
  have hBridge8 : (q11EdgeS003G022082P04U ^ 2) = N3.frac (67061990467806058660107694572169457299996441) (26042205717066336838811277728069436025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((67061990467806058660107694572169457299996441 : Int) * 1041688228682653473552451109122777441 + (108192544178240863476100000000000000 : Int) * 26042205717066336838811277728069436025000000) * (26042205717066336838811277728069436025000000 : Int) = (69766804072262080247010194572169457299996441 : Int) * 26042205717066336838811277728069436025000000 * 1041688228682653473552451109122777441 := rfl
  have hBridge21 : ((q11EdgeS003G022082P04U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = N3.frac (69766804072262080247010194572169457299996441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G022082P04LogArgument = N3.frac (69766804072262080247010194572169457299996441) (26042205717066336838811277728069436025000000) := rfl
  have hInt23 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69766804072262080247010194572169457299996441 : Int) * 26042205717066336838811277728069436025000000 = (69766804072262080247010194572169457299996441 : Int) * 26042205717066336838811277728069436025000000 := rfl
  have hBridge26 : ((q11EdgeS003G022082P04U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = q11EdgeS003G022082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G022082P04AtanArgument_exact : q11EdgeS003G022082P04U / q11EdgeS003G022082Y = q11EdgeS003G022082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G022082P04U = N3.frac (8189138566894936761979) (5103156446461967605000) := rfl
  have hBridge2 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328926350690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8189138566894936761979 : Int) * 1020631289292393521 * (1644631753450000000000 : Int) = (8189138566894936761979 : Int) * 5103156446461967605000 * (328926350690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G022082P04U / q11EdgeS003G022082Y) = N3.frac (8189138566894936761979) (1644631753450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G022082P04AtanArgument = N3.frac (8189138566894936761979) (1644631753450000000000) := rfl
  have hInt10 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8189138566894936761979 : Int) * 1644631753450000000000 = (8189138566894936761979 : Int) * 1644631753450000000000 := rfl
  have hBridge13 : (q11EdgeS003G022082P04U / q11EdgeS003G022082Y) = q11EdgeS003G022082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G022082P04LogK : Int := 2
def q11EdgeS003G022082P04LogDown : Rat := ((736395115141 : Rat) / 1099511627776)
def q11EdgeS003G022082P04LogUp : Rat := ((368197557571 : Rat) / 549755813888)
def q11EdgeS003G022082P04LogY : Rat := ((-363116512635 : Rat) / 1835906742917)
theorem q11EdgeS003G022082P04LogK_exact : logRed q11EdgeS003G022082P04LogArgument = q11EdgeS003G022082P04LogK := by
  have hBridge1 : q11EdgeS003G022082P04LogArgument = N3.frac (69766804072262080247010194572169457299996441) (26042205717066336838811277728069436025000000) := rfl
  have hInt2 : (26042205717066336838811277728069436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9145491938922060773653348599699773111253161 : Int) * 69766804072262080247010194572169457299996441 + (-24500679826405441646712315870241574485511934 : Int) * 26042205717066336838811277728069436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G022082P04LogArgument.num = (69766804072262080247010194572169457299996441 : Int) ∧ q11EdgeS003G022082P04LogArgument.den = (26042205717066336838811277728069436025000000 : Nat) := N3.canonical hInt2 (9145491938922060773653348599699773111253161) (-24500679826405441646712315870241574485511934) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 69766804072262080247010194572169457299996441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (69766804072262080247010194572169457299996441 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 69766804072262080247010194572169457299996441 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26042205717066336838811277728069436025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26042205717066336838811277728069436025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26042205717066336838811277728069436025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52084411434132673677622555456138872050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69766804072262080247010194572169457299996441 : Int) * 1 * (52084411434132673677622555456138872050000000 : Int) = (69766804072262080247010194572169457299996441 : Int) * 26042205717066336838811277728069436025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G022082P04LogArgument / pow2z (1 : Int)) = N3.frac (69766804072262080247010194572169457299996441) (52084411434132673677622555456138872050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (52084411434132673677622555456138872050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52084411434132673677622555456138872049999999 rfl
  have hInt41 : (4 : Int) * 52084411434132673677622555456138872050000000 < (69766804072262080247010194572169457299996441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 962766480255546030540361891952883699989322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G022082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G022082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G022082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 69766804072262080247010194572169457299996441 : Int) - (Nat.log2 26042205717066336838811277728069436025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G022082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G022082P04LogDown_exact : rdn (q11EdgeS003G022082P04LogArgument / pow2z q11EdgeS003G022082P04LogK) = q11EdgeS003G022082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G022082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G022082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P04LogArgument = N3.frac (69766804072262080247010194572169457299996441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (104168822868265347355245110912277744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69766804072262080247010194572169457299996441 : Int) * 1 * (104168822868265347355245110912277744100000000 : Int) = (69766804072262080247010194572169457299996441 : Int) * 26042205717066336838811277728069436025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P04LogArgument / pow2z q11EdgeS003G022082P04LogK) = N3.frac (69766804072262080247010194572169457299996441) (104168822868265347355245110912277744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (104168822868265347355245110912277744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (736395115141 : Int) * 104168822868265347355245110912277744100000000 ≤ (69766804072262080247010194572169457299996441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43451042264031910788434986538379384816745216 rfl
  have hInt18 : (69766804072262080247010194572169457299996441 : Int) * 1099511627776 < ((736395115141 : Int)+1) * 104168822868265347355245110912277744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60717780604233436566810124373898359283254783 rfl
  have hBridge19 : (rdn (q11EdgeS003G022082P04LogArgument / pow2z q11EdgeS003G022082P04LogK)) = N3.frac (736395115141) 1099511627776 := root129_rdn_cert (736395115141 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082P04LogDown = N3.frac (736395115141) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (736395115141 : Int) * 1099511627776 = (736395115141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G022082P04LogArgument / pow2z q11EdgeS003G022082P04LogK)) = q11EdgeS003G022082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082P04LogUp_exact : rup (q11EdgeS003G022082P04LogArgument / pow2z q11EdgeS003G022082P04LogK) = q11EdgeS003G022082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G022082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G022082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P04LogArgument = N3.frac (69766804072262080247010194572169457299996441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (104168822868265347355245110912277744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69766804072262080247010194572169457299996441 : Int) * 1 * (104168822868265347355245110912277744100000000 : Int) = (69766804072262080247010194572169457299996441 : Int) * 26042205717066336838811277728069436025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P04LogArgument / pow2z q11EdgeS003G022082P04LogK) = N3.frac (69766804072262080247010194572169457299996441) (104168822868265347355245110912277744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (104168822868265347355245110912277744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((736395115142 : Int)-1) * 104168822868265347355245110912277744100000000 < (69766804072262080247010194572169457299996441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43451042264031910788434986538379384816745215 rfl
  have hInt18 : (69766804072262080247010194572169457299996441 : Int) * 1099511627776 ≤ (736395115142 : Int) * 104168822868265347355245110912277744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60717780604233436566810124373898359283254784 rfl
  have hBridge19 : (rup (q11EdgeS003G022082P04LogArgument / pow2z q11EdgeS003G022082P04LogK)) = N3.frac (736395115142) 1099511627776 := root129_rup_cert (736395115142 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082P04LogUp = N3.frac (368197557571) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (736395115142 : Int) * 549755813888 = (368197557571 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G022082P04LogArgument / pow2z q11EdgeS003G022082P04LogK)) = q11EdgeS003G022082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082P04LogY_exact : logCoordinate q11EdgeS003G022082P04LogDown = q11EdgeS003G022082P04LogY := by
  have hBridge1 : q11EdgeS003G022082P04LogDown = N3.frac (736395115141) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((736395115141 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-363116512635 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G022082P04LogDown - (1 : Rat)) = N3.frac (-363116512635) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((736395115141 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1835906742917 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G022082P04LogDown + (1 : Rat)) = N3.frac (1835906742917) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-363116512635 : Int) * 1099511627776 * (1835906742917 : Int) = (-363116512635 : Int) * 1099511627776 * (1835906742917 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G022082P04LogDown - (1 : Rat)) / (q11EdgeS003G022082P04LogDown + (1 : Rat))) = N3.frac (-363116512635) (1835906742917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G022082P04LogDown = ((q11EdgeS003G022082P04LogDown - (1 : Rat)) / (q11EdgeS003G022082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G022082P04LogDown = N3.frac (-363116512635) (1835906742917) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G022082P04LogY = N3.frac (-363116512635) (1835906742917) := rfl
  have hInt23 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-363116512635 : Int) * 1835906742917 = (-363116512635 : Int) * 1835906742917 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G022082P04LogDown = q11EdgeS003G022082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G022082P04LogH0 : Rat := ((33943635517216621186299382281707258614274860456431066237455626133864745884674994874637018760227631227311542073059437945340348 : Rat) / 33496304381389955180669735593731394579926855847997124367224967043300703230346458818136559186557392456925719375147220215385573)
def q11EdgeS003G022082P04LogH1 : Rat := ((10177904810236072046475536348757734454690480914913863057078406150302850628075415153957896874713839437 : Rat) / 29813771268225927523522143271101365839926572766723275551401534417648609314670686448356926817748990471)
def q11EdgeS003G022082P04LogH2 : Rat := ((3033428122540605095198765906940191708724470348089637124101530670175340136288 : Rat) / 14742272379820630473822701791697359999417584787495692491665455342371238557065)
def q11EdgeS003G022082P04LogH3 : Rat := ((128890899376036751803453060447338126600164045884231 : Rat) / 874768614673502564635602392215877221564104036062717)
def q11EdgeS003G022082P04LogH4 : Rat := ((38262771671303019858146804 : Rat) / 333684803300122645437220011)
def q11EdgeS003G022082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082P04LogP1 : Rat := ((131853601748204114643225 : Rat) / 3370553568688107529668889)
def q11EdgeS003G022082P04LogP2 : Rat := ((17385372293974015157261490175502178869038400625 : Rat) / 11360631359396137203059771327478924955377974494321)
def q11EdgeS003G022082P04LogP3 : Rat := ((2292323954693911583869190421818924089839654793602688199642396492015625 : Rat) / 38291616570962676555383641017395740258227492954534266212118065824340879369)
def q11EdgeS003G022082P04LogP4 : Rat := ((302251169800079310105980603632709701179580373279638967003521036788811405875864260858000390625 : Rat) / 129063944884094924344251702472300285021327154834299894161911404405405235128444530079467215661251041)
def q11EdgeS003G022082P04LogP5 : Rat := ((39852905370748476023216640267358933373277737047766963402051561529398727136379123716259330987340741894619332509765625 : Rat) / 435016940018051365982723838879628501038011114909053563210713857705203938056447517118656612812433668271762589287626236563449)
def q11EdgeS003G022082P04LogP6 : Rat := ((5254749113263534407804363699273616376115284103389433576171738118576608948452880817763090731049424220824054695327553075172730954375244140625 : Rat) / 1466247899617623447980284248327570084289833529131964074768403252665290973377846838052696446127085940276572364010711389625326451839287368856209838161)
theorem q11EdgeS003G022082P04LogH6_exact : hsum (q11EdgeS003G022082P04LogY ^ 2) 6 0 = q11EdgeS003G022082P04LogH6 := by
  have hBridge1 : q11EdgeS003G022082P04LogY = N3.frac (-363116512635) (1835906742917) := rfl
  have hInt2 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363116512635 : Int) * (-363116512635 : Int) * (3370553568688107529668889 : Int) = (131853601748204114643225 : Int) * 1835906742917 * 1835906742917 := rfl
  have hBridge6 : (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) = N3.frac (131853601748204114643225) (3370553568688107529668889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P04LogY ^ 2) = (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) := pow_two q11EdgeS003G022082P04LogY
  have hBridge8 : (q11EdgeS003G022082P04LogY ^ 2) = N3.frac (131853601748204114643225) (3370553568688107529668889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G022082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G022082P04LogH5_exact : hsum (q11EdgeS003G022082P04LogY ^ 2) 5 1 = q11EdgeS003G022082P04LogH5 := by
  have hBridge1 : q11EdgeS003G022082P04LogY = N3.frac (-363116512635) (1835906742917) := rfl
  have hInt2 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363116512635 : Int) * (-363116512635 : Int) * (3370553568688107529668889 : Int) = (131853601748204114643225 : Int) * 1835906742917 * 1835906742917 := rfl
  have hBridge6 : (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) = N3.frac (131853601748204114643225) (3370553568688107529668889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P04LogY ^ 2) = (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) := pow_two q11EdgeS003G022082P04LogY
  have hBridge8 : (q11EdgeS003G022082P04LogY ^ 2) = N3.frac (131853601748204114643225) (3370553568688107529668889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131853601748204114643225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3370553568688107529668889 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G022082P04LogY ^ 2) * q11EdgeS003G022082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082P04LogY ^ 2) * q11EdgeS003G022082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082P04LogY ^ 2) * q11EdgeS003G022082P04LogH6)) = q11EdgeS003G022082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P04LogY ^ 2) 5 0 q11EdgeS003G022082P04LogH6 q11EdgeS003G022082P04LogH5 q11EdgeS003G022082P04LogH6_exact hBridge32
theorem q11EdgeS003G022082P04LogH4_exact : hsum (q11EdgeS003G022082P04LogY ^ 2) 4 2 = q11EdgeS003G022082P04LogH4 := by
  have hBridge1 : q11EdgeS003G022082P04LogY = N3.frac (-363116512635) (1835906742917) := rfl
  have hInt2 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363116512635 : Int) * (-363116512635 : Int) * (3370553568688107529668889 : Int) = (131853601748204114643225 : Int) * 1835906742917 * 1835906742917 := rfl
  have hBridge6 : (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) = N3.frac (131853601748204114643225) (3370553568688107529668889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P04LogY ^ 2) = (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) := pow_two q11EdgeS003G022082P04LogY
  have hBridge8 : (q11EdgeS003G022082P04LogY ^ 2) = N3.frac (131853601748204114643225) (3370553568688107529668889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P04LogH4 = N3.frac (38262771671303019858146804) (333684803300122645437220011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37076089255569182826357779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131853601748204114643225 : Int) * (1 : Int) * (37076089255569182826357779 : Int) = (131853601748204114643225 : Int) * 3370553568688107529668889 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G022082P04LogY ^ 2) * q11EdgeS003G022082P04LogH5) = N3.frac (131853601748204114643225) (37076089255569182826357779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37076089255569182826357779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333684803300122645437220011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37076089255569182826357779 + (131853601748204114643225 : Int) * 9) * (333684803300122645437220011 : Int) = (38262771671303019858146804 : Int) * 9 * 37076089255569182826357779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082P04LogY ^ 2) * q11EdgeS003G022082P04LogH5)) = N3.frac (38262771671303019858146804) (333684803300122645437220011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333684803300122645437220011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333684803300122645437220011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38262771671303019858146804 : Int) * 333684803300122645437220011 = (38262771671303019858146804 : Int) * 333684803300122645437220011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082P04LogY ^ 2) * q11EdgeS003G022082P04LogH5)) = q11EdgeS003G022082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P04LogY ^ 2) 4 1 q11EdgeS003G022082P04LogH5 q11EdgeS003G022082P04LogH4 q11EdgeS003G022082P04LogH5_exact hBridge32
theorem q11EdgeS003G022082P04LogH3_exact : hsum (q11EdgeS003G022082P04LogY ^ 2) 3 3 = q11EdgeS003G022082P04LogH3 := by
  have hBridge1 : q11EdgeS003G022082P04LogY = N3.frac (-363116512635) (1835906742917) := rfl
  have hInt2 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363116512635 : Int) * (-363116512635 : Int) * (3370553568688107529668889 : Int) = (131853601748204114643225 : Int) * 1835906742917 * 1835906742917 := rfl
  have hBridge6 : (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) = N3.frac (131853601748204114643225) (3370553568688107529668889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P04LogY ^ 2) = (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) := pow_two q11EdgeS003G022082P04LogY
  have hBridge8 : (q11EdgeS003G022082P04LogY ^ 2) = N3.frac (131853601748204114643225) (3370553568688107529668889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P04LogH3 = N3.frac (128890899376036751803453060447338126600164045884231) (874768614673502564635602392215877221564104036062717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P04LogH4 = N3.frac (38262771671303019858146804) (333684803300122645437220011) := rfl
  have hInt19 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333684803300122645437220011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124966944953357509233657484602268174509157719437531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131853601748204114643225 : Int) * (38262771671303019858146804 : Int) * (124966944953357509233657484602268174509157719437531 : Int) = (560564917525606081399367977867136013000903778100 : Int) * 3370553568688107529668889 * 333684803300122645437220011 := rfl
  have hBridge23 : ((q11EdgeS003G022082P04LogY ^ 2) * q11EdgeS003G022082P04LogH4) = N3.frac (560564917525606081399367977867136013000903778100) (124966944953357509233657484602268174509157719437531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124966944953357509233657484602268174509157719437531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (874768614673502564635602392215877221564104036062717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124966944953357509233657484602268174509157719437531 + (560564917525606081399367977867136013000903778100 : Int) * 7) * (874768614673502564635602392215877221564104036062717 : Int) = (128890899376036751803453060447338126600164045884231 : Int) * 7 * 124966944953357509233657484602268174509157719437531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082P04LogY ^ 2) * q11EdgeS003G022082P04LogH4)) = N3.frac (128890899376036751803453060447338126600164045884231) (874768614673502564635602392215877221564104036062717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (874768614673502564635602392215877221564104036062717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (874768614673502564635602392215877221564104036062717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128890899376036751803453060447338126600164045884231 : Int) * 874768614673502564635602392215877221564104036062717 = (128890899376036751803453060447338126600164045884231 : Int) * 874768614673502564635602392215877221564104036062717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082P04LogY ^ 2) * q11EdgeS003G022082P04LogH4)) = q11EdgeS003G022082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P04LogY ^ 2) 3 2 q11EdgeS003G022082P04LogH4 q11EdgeS003G022082P04LogH3 q11EdgeS003G022082P04LogH4_exact hBridge32
theorem q11EdgeS003G022082P04LogH2_exact : hsum (q11EdgeS003G022082P04LogY ^ 2) 2 4 = q11EdgeS003G022082P04LogH2 := by
  have hBridge1 : q11EdgeS003G022082P04LogY = N3.frac (-363116512635) (1835906742917) := rfl
  have hInt2 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363116512635 : Int) * (-363116512635 : Int) * (3370553568688107529668889 : Int) = (131853601748204114643225 : Int) * 1835906742917 * 1835906742917 := rfl
  have hBridge6 : (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) = N3.frac (131853601748204114643225) (3370553568688107529668889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P04LogY ^ 2) = (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) := pow_two q11EdgeS003G022082P04LogY
  have hBridge8 : (q11EdgeS003G022082P04LogY ^ 2) = N3.frac (131853601748204114643225) (3370553568688107529668889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P04LogH2 = N3.frac (3033428122540605095198765906940191708724470348089637124101530670175340136288) (14742272379820630473822701791697359999417584787495692491665455342371238557065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P04LogH3 = N3.frac (128890899376036751803453060447338126600164045884231) (874768614673502564635602392215877221564104036062717) := rfl
  have hInt19 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (874768614673502564635602392215877221564104036062717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2948454475964126094764540358339471999883516957499138498333091068474247711413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131853601748204114643225 : Int) * (128890899376036751803453060447338126600164045884231 : Int) * (2948454475964126094764540358339471999883516957499138498333091068474247711413 : Int) = (16994729315295800086845109720143941768190678118099725153687920340218484975 : Int) * 3370553568688107529668889 * 874768614673502564635602392215877221564104036062717 := rfl
  have hBridge23 : ((q11EdgeS003G022082P04LogY ^ 2) * q11EdgeS003G022082P04LogH3) = N3.frac (16994729315295800086845109720143941768190678118099725153687920340218484975) (2948454475964126094764540358339471999883516957499138498333091068474247711413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2948454475964126094764540358339471999883516957499138498333091068474247711413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14742272379820630473822701791697359999417584787495692491665455342371238557065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2948454475964126094764540358339471999883516957499138498333091068474247711413 + (16994729315295800086845109720143941768190678118099725153687920340218484975 : Int) * 5) * (14742272379820630473822701791697359999417584787495692491665455342371238557065 : Int) = (3033428122540605095198765906940191708724470348089637124101530670175340136288 : Int) * 5 * 2948454475964126094764540358339471999883516957499138498333091068474247711413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082P04LogY ^ 2) * q11EdgeS003G022082P04LogH3)) = N3.frac (3033428122540605095198765906940191708724470348089637124101530670175340136288) (14742272379820630473822701791697359999417584787495692491665455342371238557065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14742272379820630473822701791697359999417584787495692491665455342371238557065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14742272379820630473822701791697359999417584787495692491665455342371238557065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3033428122540605095198765906940191708724470348089637124101530670175340136288 : Int) * 14742272379820630473822701791697359999417584787495692491665455342371238557065 = (3033428122540605095198765906940191708724470348089637124101530670175340136288 : Int) * 14742272379820630473822701791697359999417584787495692491665455342371238557065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082P04LogY ^ 2) * q11EdgeS003G022082P04LogH3)) = q11EdgeS003G022082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P04LogY ^ 2) 2 3 q11EdgeS003G022082P04LogH3 q11EdgeS003G022082P04LogH2 q11EdgeS003G022082P04LogH3_exact hBridge32
theorem q11EdgeS003G022082P04LogH1_exact : hsum (q11EdgeS003G022082P04LogY ^ 2) 1 5 = q11EdgeS003G022082P04LogH1 := by
  have hBridge1 : q11EdgeS003G022082P04LogY = N3.frac (-363116512635) (1835906742917) := rfl
  have hInt2 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363116512635 : Int) * (-363116512635 : Int) * (3370553568688107529668889 : Int) = (131853601748204114643225 : Int) * 1835906742917 * 1835906742917 := rfl
  have hBridge6 : (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) = N3.frac (131853601748204114643225) (3370553568688107529668889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P04LogY ^ 2) = (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) := pow_two q11EdgeS003G022082P04LogY
  have hBridge8 : (q11EdgeS003G022082P04LogY ^ 2) = N3.frac (131853601748204114643225) (3370553568688107529668889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P04LogH1 = N3.frac (10177904810236072046475536348757734454690480914913863057078406150302850628075415153957896874713839437) (29813771268225927523522143271101365839926572766723275551401534417648609314670686448356926817748990471) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P04LogH2 = N3.frac (3033428122540605095198765906940191708724470348089637124101530670175340136288) (14742272379820630473822701791697359999417584787495692491665455342371238557065) := rfl
  have hInt19 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14742272379820630473822701791697359999417584787495692491665455342371238557065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9937923756075309174507381090367121946642190922241091850467178139216203104890228816118975605916330157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131853601748204114643225 : Int) * (3033428122540605095198765906940191708724470348089637124101530670175340136288 : Int) * (9937923756075309174507381090367121946642190922241091850467178139216203104890228816118975605916330157 : Int) = (79993684720254290656051752796870836016096664224257068870409337028882507728395445946307089599169760 : Int) * 3370553568688107529668889 * 14742272379820630473822701791697359999417584787495692491665455342371238557065 := rfl
  have hBridge23 : ((q11EdgeS003G022082P04LogY ^ 2) * q11EdgeS003G022082P04LogH2) = N3.frac (79993684720254290656051752796870836016096664224257068870409337028882507728395445946307089599169760) (9937923756075309174507381090367121946642190922241091850467178139216203104890228816118975605916330157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9937923756075309174507381090367121946642190922241091850467178139216203104890228816118975605916330157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29813771268225927523522143271101365839926572766723275551401534417648609314670686448356926817748990471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9937923756075309174507381090367121946642190922241091850467178139216203104890228816118975605916330157 + (79993684720254290656051752796870836016096664224257068870409337028882507728395445946307089599169760 : Int) * 3) * (29813771268225927523522143271101365839926572766723275551401534417648609314670686448356926817748990471 : Int) = (10177904810236072046475536348757734454690480914913863057078406150302850628075415153957896874713839437 : Int) * 3 * 9937923756075309174507381090367121946642190922241091850467178139216203104890228816118975605916330157 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082P04LogY ^ 2) * q11EdgeS003G022082P04LogH2)) = N3.frac (10177904810236072046475536348757734454690480914913863057078406150302850628075415153957896874713839437) (29813771268225927523522143271101365839926572766723275551401534417648609314670686448356926817748990471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29813771268225927523522143271101365839926572766723275551401534417648609314670686448356926817748990471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29813771268225927523522143271101365839926572766723275551401534417648609314670686448356926817748990471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10177904810236072046475536348757734454690480914913863057078406150302850628075415153957896874713839437 : Int) * 29813771268225927523522143271101365839926572766723275551401534417648609314670686448356926817748990471 = (10177904810236072046475536348757734454690480914913863057078406150302850628075415153957896874713839437 : Int) * 29813771268225927523522143271101365839926572766723275551401534417648609314670686448356926817748990471 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082P04LogY ^ 2) * q11EdgeS003G022082P04LogH2)) = q11EdgeS003G022082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P04LogY ^ 2) 1 4 q11EdgeS003G022082P04LogH2 q11EdgeS003G022082P04LogH1 q11EdgeS003G022082P04LogH2_exact hBridge32
theorem q11EdgeS003G022082P04LogH0_exact : hsum (q11EdgeS003G022082P04LogY ^ 2) 0 6 = q11EdgeS003G022082P04LogH0 := by
  have hBridge1 : q11EdgeS003G022082P04LogY = N3.frac (-363116512635) (1835906742917) := rfl
  have hInt2 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363116512635 : Int) * (-363116512635 : Int) * (3370553568688107529668889 : Int) = (131853601748204114643225 : Int) * 1835906742917 * 1835906742917 := rfl
  have hBridge6 : (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) = N3.frac (131853601748204114643225) (3370553568688107529668889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P04LogY ^ 2) = (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) := pow_two q11EdgeS003G022082P04LogY
  have hBridge8 : (q11EdgeS003G022082P04LogY ^ 2) = N3.frac (131853601748204114643225) (3370553568688107529668889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P04LogH0 = N3.frac (33943635517216621186299382281707258614274860456431066237455626133864745884674994874637018760227631227311542073059437945340348) (33496304381389955180669735593731394579926855847997124367224967043300703230346458818136559186557392456925719375147220215385573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P04LogH1 = N3.frac (10177904810236072046475536348757734454690480914913863057078406150302850628075415153957896874713839437) (29813771268225927523522143271101365839926572766723275551401534417648609314670686448356926817748990471) := rfl
  have hInt19 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29813771268225927523522143271101365839926572766723275551401534417648609314670686448356926817748990471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33496304381389955180669735593731394579926855847997124367224967043300703230346458818136559186557392456925719375147220215385573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131853601748204114643225 : Int) * (10177904810236072046475536348757734454690480914913863057078406150302850628075415153957896874713839437 : Int) * (33496304381389955180669735593731394579926855847997124367224967043300703230346458818136559186557392456925719375147220215385573 : Int) = (447331135826666005629646687975864034348004608433941870230659090564042654328536056500459573670238770385822697912217729954775 : Int) * 3370553568688107529668889 * 29813771268225927523522143271101365839926572766723275551401534417648609314670686448356926817748990471 := rfl
  have hBridge23 : ((q11EdgeS003G022082P04LogY ^ 2) * q11EdgeS003G022082P04LogH1) = N3.frac (447331135826666005629646687975864034348004608433941870230659090564042654328536056500459573670238770385822697912217729954775) (33496304381389955180669735593731394579926855847997124367224967043300703230346458818136559186557392456925719375147220215385573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33496304381389955180669735593731394579926855847997124367224967043300703230346458818136559186557392456925719375147220215385573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33496304381389955180669735593731394579926855847997124367224967043300703230346458818136559186557392456925719375147220215385573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33496304381389955180669735593731394579926855847997124367224967043300703230346458818136559186557392456925719375147220215385573 + (447331135826666005629646687975864034348004608433941870230659090564042654328536056500459573670238770385822697912217729954775 : Int) * 1) * (33496304381389955180669735593731394579926855847997124367224967043300703230346458818136559186557392456925719375147220215385573 : Int) = (33943635517216621186299382281707258614274860456431066237455626133864745884674994874637018760227631227311542073059437945340348 : Int) * 1 * 33496304381389955180669735593731394579926855847997124367224967043300703230346458818136559186557392456925719375147220215385573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082P04LogY ^ 2) * q11EdgeS003G022082P04LogH1)) = N3.frac (33943635517216621186299382281707258614274860456431066237455626133864745884674994874637018760227631227311542073059437945340348) (33496304381389955180669735593731394579926855847997124367224967043300703230346458818136559186557392456925719375147220215385573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33496304381389955180669735593731394579926855847997124367224967043300703230346458818136559186557392456925719375147220215385573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33496304381389955180669735593731394579926855847997124367224967043300703230346458818136559186557392456925719375147220215385573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33943635517216621186299382281707258614274860456431066237455626133864745884674994874637018760227631227311542073059437945340348 : Int) * 33496304381389955180669735593731394579926855847997124367224967043300703230346458818136559186557392456925719375147220215385573 = (33943635517216621186299382281707258614274860456431066237455626133864745884674994874637018760227631227311542073059437945340348 : Int) * 33496304381389955180669735593731394579926855847997124367224967043300703230346458818136559186557392456925719375147220215385573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082P04LogY ^ 2) * q11EdgeS003G022082P04LogH1)) = q11EdgeS003G022082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P04LogY ^ 2) 0 5 q11EdgeS003G022082P04LogH1 q11EdgeS003G022082P04LogH0 q11EdgeS003G022082P04LogH1_exact hBridge32
theorem q11EdgeS003G022082P04LogP0_exact : (q11EdgeS003G022082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G022082P04LogP0 := by
  have hBridge1 : q11EdgeS003G022082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G022082P04LogP1_exact : (q11EdgeS003G022082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G022082P04LogP1 := by
  have hBridge1 : q11EdgeS003G022082P04LogP1 = N3.frac (131853601748204114643225) (3370553568688107529668889) := rfl
  have hBridge2 : q11EdgeS003G022082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082P04LogY = N3.frac (-363116512635) (1835906742917) := rfl
  have hInt4 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363116512635 : Int) * (-363116512635 : Int) * (3370553568688107529668889 : Int) = (131853601748204114643225 : Int) * 1835906742917 * 1835906742917 := rfl
  have hBridge8 : (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) = N3.frac (131853601748204114643225) (3370553568688107529668889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P04LogY ^ 2) = (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) := pow_two q11EdgeS003G022082P04LogY
  have hBridge10 : (q11EdgeS003G022082P04LogY ^ 2) = N3.frac (131853601748204114643225) (3370553568688107529668889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (131853601748204114643225 : Int) * (3370553568688107529668889 : Int) = (131853601748204114643225 : Int) * 1 * 3370553568688107529668889 := rfl
  have hBridge15 : (q11EdgeS003G022082P04LogP0 * (q11EdgeS003G022082P04LogY ^ 2)) = N3.frac (131853601748204114643225) (3370553568688107529668889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131853601748204114643225 : Int) * 3370553568688107529668889 = (131853601748204114643225 : Int) * 3370553568688107529668889 := rfl
  have hBridge19 : (q11EdgeS003G022082P04LogP0 * (q11EdgeS003G022082P04LogY ^ 2)) = q11EdgeS003G022082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P04LogY ^ 2) 0 q11EdgeS003G022082P04LogP0 q11EdgeS003G022082P04LogP1 q11EdgeS003G022082P04LogP0_exact hBridge19
theorem q11EdgeS003G022082P04LogP2_exact : (q11EdgeS003G022082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G022082P04LogP2 := by
  have hBridge1 : q11EdgeS003G022082P04LogP2 = N3.frac (17385372293974015157261490175502178869038400625) (11360631359396137203059771327478924955377974494321) := rfl
  have hBridge2 : q11EdgeS003G022082P04LogP1 = N3.frac (131853601748204114643225) (3370553568688107529668889) := rfl
  have hBridge3 : q11EdgeS003G022082P04LogY = N3.frac (-363116512635) (1835906742917) := rfl
  have hInt4 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363116512635 : Int) * (-363116512635 : Int) * (3370553568688107529668889 : Int) = (131853601748204114643225 : Int) * 1835906742917 * 1835906742917 := rfl
  have hBridge8 : (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) = N3.frac (131853601748204114643225) (3370553568688107529668889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P04LogY ^ 2) = (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) := pow_two q11EdgeS003G022082P04LogY
  have hBridge10 : (q11EdgeS003G022082P04LogY ^ 2) = N3.frac (131853601748204114643225) (3370553568688107529668889) := hBridge9.trans hBridge8
  have hInt11 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11360631359396137203059771327478924955377974494321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131853601748204114643225 : Int) * (131853601748204114643225 : Int) * (11360631359396137203059771327478924955377974494321 : Int) = (17385372293974015157261490175502178869038400625 : Int) * 3370553568688107529668889 * 3370553568688107529668889 := rfl
  have hBridge15 : (q11EdgeS003G022082P04LogP1 * (q11EdgeS003G022082P04LogY ^ 2)) = N3.frac (17385372293974015157261490175502178869038400625) (11360631359396137203059771327478924955377974494321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11360631359396137203059771327478924955377974494321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11360631359396137203059771327478924955377974494321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17385372293974015157261490175502178869038400625 : Int) * 11360631359396137203059771327478924955377974494321 = (17385372293974015157261490175502178869038400625 : Int) * 11360631359396137203059771327478924955377974494321 := rfl
  have hBridge19 : (q11EdgeS003G022082P04LogP1 * (q11EdgeS003G022082P04LogY ^ 2)) = q11EdgeS003G022082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P04LogY ^ 2) 1 q11EdgeS003G022082P04LogP1 q11EdgeS003G022082P04LogP2 q11EdgeS003G022082P04LogP1_exact hBridge19
theorem q11EdgeS003G022082P04LogP3_exact : (q11EdgeS003G022082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G022082P04LogP3 := by
  have hBridge1 : q11EdgeS003G022082P04LogP3 = N3.frac (2292323954693911583869190421818924089839654793602688199642396492015625) (38291616570962676555383641017395740258227492954534266212118065824340879369) := rfl
  have hBridge2 : q11EdgeS003G022082P04LogP2 = N3.frac (17385372293974015157261490175502178869038400625) (11360631359396137203059771327478924955377974494321) := rfl
  have hBridge3 : q11EdgeS003G022082P04LogY = N3.frac (-363116512635) (1835906742917) := rfl
  have hInt4 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363116512635 : Int) * (-363116512635 : Int) * (3370553568688107529668889 : Int) = (131853601748204114643225 : Int) * 1835906742917 * 1835906742917 := rfl
  have hBridge8 : (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) = N3.frac (131853601748204114643225) (3370553568688107529668889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P04LogY ^ 2) = (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) := pow_two q11EdgeS003G022082P04LogY
  have hBridge10 : (q11EdgeS003G022082P04LogY ^ 2) = N3.frac (131853601748204114643225) (3370553568688107529668889) := hBridge9.trans hBridge8
  have hInt11 : (11360631359396137203059771327478924955377974494321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38291616570962676555383641017395740258227492954534266212118065824340879369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17385372293974015157261490175502178869038400625 : Int) * (131853601748204114643225 : Int) * (38291616570962676555383641017395740258227492954534266212118065824340879369 : Int) = (2292323954693911583869190421818924089839654793602688199642396492015625 : Int) * 11360631359396137203059771327478924955377974494321 * 3370553568688107529668889 := rfl
  have hBridge15 : (q11EdgeS003G022082P04LogP2 * (q11EdgeS003G022082P04LogY ^ 2)) = N3.frac (2292323954693911583869190421818924089839654793602688199642396492015625) (38291616570962676555383641017395740258227492954534266212118065824340879369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38291616570962676555383641017395740258227492954534266212118065824340879369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38291616570962676555383641017395740258227492954534266212118065824340879369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2292323954693911583869190421818924089839654793602688199642396492015625 : Int) * 38291616570962676555383641017395740258227492954534266212118065824340879369 = (2292323954693911583869190421818924089839654793602688199642396492015625 : Int) * 38291616570962676555383641017395740258227492954534266212118065824340879369 := rfl
  have hBridge19 : (q11EdgeS003G022082P04LogP2 * (q11EdgeS003G022082P04LogY ^ 2)) = q11EdgeS003G022082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P04LogY ^ 2) 2 q11EdgeS003G022082P04LogP2 q11EdgeS003G022082P04LogP3 q11EdgeS003G022082P04LogP2_exact hBridge19
theorem q11EdgeS003G022082P04LogP4_exact : (q11EdgeS003G022082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G022082P04LogP4 := by
  have hBridge1 : q11EdgeS003G022082P04LogP4 = N3.frac (302251169800079310105980603632709701179580373279638967003521036788811405875864260858000390625) (129063944884094924344251702472300285021327154834299894161911404405405235128444530079467215661251041) := rfl
  have hBridge2 : q11EdgeS003G022082P04LogP3 = N3.frac (2292323954693911583869190421818924089839654793602688199642396492015625) (38291616570962676555383641017395740258227492954534266212118065824340879369) := rfl
  have hBridge3 : q11EdgeS003G022082P04LogY = N3.frac (-363116512635) (1835906742917) := rfl
  have hInt4 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363116512635 : Int) * (-363116512635 : Int) * (3370553568688107529668889 : Int) = (131853601748204114643225 : Int) * 1835906742917 * 1835906742917 := rfl
  have hBridge8 : (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) = N3.frac (131853601748204114643225) (3370553568688107529668889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P04LogY ^ 2) = (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) := pow_two q11EdgeS003G022082P04LogY
  have hBridge10 : (q11EdgeS003G022082P04LogY ^ 2) = N3.frac (131853601748204114643225) (3370553568688107529668889) := hBridge9.trans hBridge8
  have hInt11 : (38291616570962676555383641017395740258227492954534266212118065824340879369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129063944884094924344251702472300285021327154834299894161911404405405235128444530079467215661251041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2292323954693911583869190421818924089839654793602688199642396492015625 : Int) * (131853601748204114643225 : Int) * (129063944884094924344251702472300285021327154834299894161911404405405235128444530079467215661251041 : Int) = (302251169800079310105980603632709701179580373279638967003521036788811405875864260858000390625 : Int) * 38291616570962676555383641017395740258227492954534266212118065824340879369 * 3370553568688107529668889 := rfl
  have hBridge15 : (q11EdgeS003G022082P04LogP3 * (q11EdgeS003G022082P04LogY ^ 2)) = N3.frac (302251169800079310105980603632709701179580373279638967003521036788811405875864260858000390625) (129063944884094924344251702472300285021327154834299894161911404405405235128444530079467215661251041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129063944884094924344251702472300285021327154834299894161911404405405235128444530079467215661251041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (129063944884094924344251702472300285021327154834299894161911404405405235128444530079467215661251041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (302251169800079310105980603632709701179580373279638967003521036788811405875864260858000390625 : Int) * 129063944884094924344251702472300285021327154834299894161911404405405235128444530079467215661251041 = (302251169800079310105980603632709701179580373279638967003521036788811405875864260858000390625 : Int) * 129063944884094924344251702472300285021327154834299894161911404405405235128444530079467215661251041 := rfl
  have hBridge19 : (q11EdgeS003G022082P04LogP3 * (q11EdgeS003G022082P04LogY ^ 2)) = q11EdgeS003G022082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P04LogY ^ 2) 3 q11EdgeS003G022082P04LogP3 q11EdgeS003G022082P04LogP4 q11EdgeS003G022082P04LogP3_exact hBridge19
theorem q11EdgeS003G022082P04LogP5_exact : (q11EdgeS003G022082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G022082P04LogP5 := by
  have hBridge1 : q11EdgeS003G022082P04LogP5 = N3.frac (39852905370748476023216640267358933373277737047766963402051561529398727136379123716259330987340741894619332509765625) (435016940018051365982723838879628501038011114909053563210713857705203938056447517118656612812433668271762589287626236563449) := rfl
  have hBridge2 : q11EdgeS003G022082P04LogP4 = N3.frac (302251169800079310105980603632709701179580373279638967003521036788811405875864260858000390625) (129063944884094924344251702472300285021327154834299894161911404405405235128444530079467215661251041) := rfl
  have hBridge3 : q11EdgeS003G022082P04LogY = N3.frac (-363116512635) (1835906742917) := rfl
  have hInt4 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363116512635 : Int) * (-363116512635 : Int) * (3370553568688107529668889 : Int) = (131853601748204114643225 : Int) * 1835906742917 * 1835906742917 := rfl
  have hBridge8 : (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) = N3.frac (131853601748204114643225) (3370553568688107529668889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P04LogY ^ 2) = (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) := pow_two q11EdgeS003G022082P04LogY
  have hBridge10 : (q11EdgeS003G022082P04LogY ^ 2) = N3.frac (131853601748204114643225) (3370553568688107529668889) := hBridge9.trans hBridge8
  have hInt11 : (129063944884094924344251702472300285021327154834299894161911404405405235128444530079467215661251041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (435016940018051365982723838879628501038011114909053563210713857705203938056447517118656612812433668271762589287626236563449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (302251169800079310105980603632709701179580373279638967003521036788811405875864260858000390625 : Int) * (131853601748204114643225 : Int) * (435016940018051365982723838879628501038011114909053563210713857705203938056447517118656612812433668271762589287626236563449 : Int) = (39852905370748476023216640267358933373277737047766963402051561529398727136379123716259330987340741894619332509765625 : Int) * 129063944884094924344251702472300285021327154834299894161911404405405235128444530079467215661251041 * 3370553568688107529668889 := rfl
  have hBridge15 : (q11EdgeS003G022082P04LogP4 * (q11EdgeS003G022082P04LogY ^ 2)) = N3.frac (39852905370748476023216640267358933373277737047766963402051561529398727136379123716259330987340741894619332509765625) (435016940018051365982723838879628501038011114909053563210713857705203938056447517118656612812433668271762589287626236563449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (435016940018051365982723838879628501038011114909053563210713857705203938056447517118656612812433668271762589287626236563449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (435016940018051365982723838879628501038011114909053563210713857705203938056447517118656612812433668271762589287626236563449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39852905370748476023216640267358933373277737047766963402051561529398727136379123716259330987340741894619332509765625 : Int) * 435016940018051365982723838879628501038011114909053563210713857705203938056447517118656612812433668271762589287626236563449 = (39852905370748476023216640267358933373277737047766963402051561529398727136379123716259330987340741894619332509765625 : Int) * 435016940018051365982723838879628501038011114909053563210713857705203938056447517118656612812433668271762589287626236563449 := rfl
  have hBridge19 : (q11EdgeS003G022082P04LogP4 * (q11EdgeS003G022082P04LogY ^ 2)) = q11EdgeS003G022082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P04LogY ^ 2) 4 q11EdgeS003G022082P04LogP4 q11EdgeS003G022082P04LogP5 q11EdgeS003G022082P04LogP4_exact hBridge19
theorem q11EdgeS003G022082P04LogP6_exact : (q11EdgeS003G022082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G022082P04LogP6 := by
  have hBridge1 : q11EdgeS003G022082P04LogP6 = N3.frac (5254749113263534407804363699273616376115284103389433576171738118576608948452880817763090731049424220824054695327553075172730954375244140625) (1466247899617623447980284248327570084289833529131964074768403252665290973377846838052696446127085940276572364010711389625326451839287368856209838161) := rfl
  have hBridge2 : q11EdgeS003G022082P04LogP5 = N3.frac (39852905370748476023216640267358933373277737047766963402051561529398727136379123716259330987340741894619332509765625) (435016940018051365982723838879628501038011114909053563210713857705203938056447517118656612812433668271762589287626236563449) := rfl
  have hBridge3 : q11EdgeS003G022082P04LogY = N3.frac (-363116512635) (1835906742917) := rfl
  have hInt4 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363116512635 : Int) * (-363116512635 : Int) * (3370553568688107529668889 : Int) = (131853601748204114643225 : Int) * 1835906742917 * 1835906742917 := rfl
  have hBridge8 : (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) = N3.frac (131853601748204114643225) (3370553568688107529668889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P04LogY ^ 2) = (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) := pow_two q11EdgeS003G022082P04LogY
  have hBridge10 : (q11EdgeS003G022082P04LogY ^ 2) = N3.frac (131853601748204114643225) (3370553568688107529668889) := hBridge9.trans hBridge8
  have hInt11 : (435016940018051365982723838879628501038011114909053563210713857705203938056447517118656612812433668271762589287626236563449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1466247899617623447980284248327570084289833529131964074768403252665290973377846838052696446127085940276572364010711389625326451839287368856209838161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39852905370748476023216640267358933373277737047766963402051561529398727136379123716259330987340741894619332509765625 : Int) * (131853601748204114643225 : Int) * (1466247899617623447980284248327570084289833529131964074768403252665290973377846838052696446127085940276572364010711389625326451839287368856209838161 : Int) = (5254749113263534407804363699273616376115284103389433576171738118576608948452880817763090731049424220824054695327553075172730954375244140625 : Int) * 435016940018051365982723838879628501038011114909053563210713857705203938056447517118656612812433668271762589287626236563449 * 3370553568688107529668889 := rfl
  have hBridge15 : (q11EdgeS003G022082P04LogP5 * (q11EdgeS003G022082P04LogY ^ 2)) = N3.frac (5254749113263534407804363699273616376115284103389433576171738118576608948452880817763090731049424220824054695327553075172730954375244140625) (1466247899617623447980284248327570084289833529131964074768403252665290973377846838052696446127085940276572364010711389625326451839287368856209838161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1466247899617623447980284248327570084289833529131964074768403252665290973377846838052696446127085940276572364010711389625326451839287368856209838161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1466247899617623447980284248327570084289833529131964074768403252665290973377846838052696446127085940276572364010711389625326451839287368856209838161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5254749113263534407804363699273616376115284103389433576171738118576608948452880817763090731049424220824054695327553075172730954375244140625 : Int) * 1466247899617623447980284248327570084289833529131964074768403252665290973377846838052696446127085940276572364010711389625326451839287368856209838161 = (5254749113263534407804363699273616376115284103389433576171738118576608948452880817763090731049424220824054695327553075172730954375244140625 : Int) * 1466247899617623447980284248327570084289833529131964074768403252665290973377846838052696446127085940276572364010711389625326451839287368856209838161 := rfl
  have hBridge19 : (q11EdgeS003G022082P04LogP5 * (q11EdgeS003G022082P04LogY ^ 2)) = q11EdgeS003G022082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P04LogY ^ 2) 5 q11EdgeS003G022082P04LogP5 q11EdgeS003G022082P04LogP6 q11EdgeS003G022082P04LogP5_exact hBridge19
def q11EdgeS003G022082P04LogPositive : QI := ⟨((541751253905 : Rat) / 549755813888), ((1083502511057 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G022082P04LogPositive_exact : logPos q11EdgeS003G022082P04LogArgument q11EdgeS003G022082P04LogK = q11EdgeS003G022082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G022082P04LogArgument q11EdgeS003G022082P04LogK q11EdgeS003G022082P04LogDown q11EdgeS003G022082P04LogUp q11EdgeS003G022082P04LogY q11EdgeS003G022082P04LogH0 q11EdgeS003G022082P04LogP6 q11EdgeS003G022082P04LogPositive
    q11EdgeS003G022082P04LogDown_exact q11EdgeS003G022082P04LogUp_exact q11EdgeS003G022082P04LogY_exact q11EdgeS003G022082P04LogH0_exact q11EdgeS003G022082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P04LogDown = N3.frac (736395115141) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G022082P04LogUp = N3.frac (368197557571) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G022082P04LogY = N3.frac (-363116512635) (1835906742917) := rfl
  have hBridge7 : q11EdgeS003G022082P04LogH0 = N3.frac (33943635517216621186299382281707258614274860456431066237455626133864745884674994874637018760227631227311542073059437945340348) (33496304381389955180669735593731394579926855847997124367224967043300703230346458818136559186557392456925719375147220215385573) := rfl
  have hBridge8 : q11EdgeS003G022082P04LogP6 = N3.frac (5254749113263534407804363699273616376115284103389433576171738118576608948452880817763090731049424220824054695327553075172730954375244140625) (1466247899617623447980284248327570084289833529131964074768403252665290973377846838052696446127085940276572364010711389625326451839287368856209838161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (736395115141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 736395115140 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G022082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1835906742917 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1835906742916 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-363116512635 : Int) * 1 < (0 : Int) * 1835906742917 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363116512634 rfl
  have hBridge16 : q11EdgeS003G022082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G022082P04LogY) = N3.frac (363116512635) (1835906742917) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-363116512635) (1835906742917))
  have hInt18 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33496304381389955180669735593731394579926855847997124367224967043300703230346458818136559186557392456925719375147220215385573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61496091076594069165003984552562987785801661347992974635014163870268861772640987602269963623513977355683001677033693502995066537741736441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-363116512635 : Int) * (33943635517216621186299382281707258614274860456431066237455626133864745884674994874637018760227631227311542073059437945340348 : Int) * (61496091076594069165003984552562987785801661347992974635014163870268861772640987602269963623513977355683001677033693502995066537741736441 : Int) = (-12325494555165223987026888335188248901981549958290513130419577777289334200413652029264693263686928690028192124253421491785176913917296980 : Int) * 1835906742917 * 33496304381389955180669735593731394579926855847997124367224967043300703230346458818136559186557392456925719375147220215385573 := rfl
  have hBridge22 : (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogH0) = N3.frac (-12325494555165223987026888335188248901981549958290513130419577777289334200413652029264693263686928690028192124253421491785176913917296980) (61496091076594069165003984552562987785801661347992974635014163870268861772640987602269963623513977355683001677033693502995066537741736441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (61496091076594069165003984552562987785801661347992974635014163870268861772640987602269963623513977355683001677033693502995066537741736441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61496091076594069165003984552562987785801661347992974635014163870268861772640987602269963623513977355683001677033693502995066537741736441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12325494555165223987026888335188248901981549958290513130419577777289334200413652029264693263686928690028192124253421491785176913917296980 : Int) * (61496091076594069165003984552562987785801661347992974635014163870268861772640987602269963623513977355683001677033693502995066537741736441 : Int) = (-24650989110330447974053776670376497803963099916581026260839155554578668400827304058529386527373857380056384248506842983570353827834593960 : Int) * 1 * 61496091076594069165003984552562987785801661347992974635014163870268861772640987602269963623513977355683001677033693502995066537741736441 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogH0)) = N3.frac (-24650989110330447974053776670376497803963099916581026260839155554578668400827304058529386527373857380056384248506842983570353827834593960) (61496091076594069165003984552562987785801661347992974635014163870268861772640987602269963623513977355683001677033693502995066537741736441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1466247899617623447980284248327570084289833529131964074768403252665290973377846838052696446127085940276572364010711389625326451839287368856209838161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2691894405695883434113650836378908797941595425484803598783114676705562950110203346011813107218479507665706354971760058227148031169110337295182987687653203055637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (363116512635 : Int) * (5254749113263534407804363699273616376115284103389433576171738118576608948452880817763090731049424220824054695327553075172730954375244140625 : Int) * (2691894405695883434113650836378908797941595425484803598783114676705562950110203346011813107218479507665706354971760058227148031169110337295182987687653203055637 : Int) = (1908086172780113237876250473815423461159808472345023903487458179464034351446344561165420467877759636890332886887838501684592064401853947520467529296875 : Int) * 1835906742917 * 1466247899617623447980284248327570084289833529131964074768403252665290973377846838052696446127085940276572364010711389625326451839287368856209838161 := rfl
  have hBridge32 : ((-q11EdgeS003G022082P04LogY) * q11EdgeS003G022082P04LogP6) = N3.frac (1908086172780113237876250473815423461159808472345023903487458179464034351446344561165420467877759636890332886887838501684592064401853947520467529296875) (2691894405695883434113650836378908797941595425484803598783114676705562950110203346011813107218479507665706354971760058227148031169110337295182987687653203055637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1835906742917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-363116512635 : Int) * (-363116512635 : Int) * (3370553568688107529668889 : Int) = (131853601748204114643225 : Int) * 1835906742917 * 1835906742917 := rfl
  have hBridge37 : (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) = N3.frac (131853601748204114643225) (3370553568688107529668889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G022082P04LogY ^ 2) = (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogY) := pow_two q11EdgeS003G022082P04LogY
  have hBridge39 : (q11EdgeS003G022082P04LogY ^ 2) = N3.frac (131853601748204114643225) (3370553568688107529668889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3370553568688107529668889 - (131853601748204114643225 : Int) * 1) * (3370553568688107529668889 : Int) = (3238699966939903415025664 : Int) * 1 * 3370553568688107529668889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G022082P04LogY ^ 2)) = N3.frac (3238699966939903415025664) (3370553568688107529668889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2691894405695883434113650836378908797941595425484803598783114676705562950110203346011813107218479507665706354971760058227148031169110337295182987687653203055637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3370553568688107529668889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2586589456320759756027533519721732824874624900941865034426573364005860700389342726331337020716561222465799031187791581526694636915839844224470270942213635571712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3238699966939903415025664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1908086172780113237876250473815423461159808472345023903487458179464034351446344561165420467877759636890332886887838501684592064401853947520467529296875 : Int) * 3370553568688107529668889 * (2586589456320759756027533519721732824874624900941865034426573364005860700389342726331337020716561222465799031187791581526694636915839844224470270942213635571712 : Int) = (1908086172780113237876250473815423461159808472345023903487458179464034351446344561165420467877759636890332886887838501684592064401853947520467529296875 : Int) * 2691894405695883434113650836378908797941595425484803598783114676705562950110203346011813107218479507665706354971760058227148031169110337295182987687653203055637 * (3238699966939903415025664 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G022082P04LogY) * q11EdgeS003G022082P04LogP6) / ((1 : Rat) - (q11EdgeS003G022082P04LogY ^ 2))) = N3.frac (1908086172780113237876250473815423461159808472345023903487458179464034351446344561165420467877759636890332886887838501684592064401853947520467529296875) (2586589456320759756027533519721732824874624900941865034426573364005860700389342726331337020716561222465799031187791581526694636915839844224470270942213635571712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2586589456320759756027533519721732824874624900941865034426573364005860700389342726331337020716561222465799031187791581526694636915839844224470270942213635571712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1293294728160379878013766759860866412437312450470932517213286682002930350194671363165668510358280611232899515593895790763347318457919922112235135471106817785856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1908086172780113237876250473815423461159808472345023903487458179464034351446344561165420467877759636890332886887838501684592064401853947520467529296875 : Int) * (1293294728160379878013766759860866412437312450470932517213286682002930350194671363165668510358280611232899515593895790763347318457919922112235135471106817785856 : Int) = (1908086172780113237876250473815423461159808472345023903487458179464034351446344561165420467877759636890332886887838501684592064401853947520467529296875 : Int) * 1 * 2586589456320759756027533519721732824874624900941865034426573364005860700389342726331337020716561222465799031187791581526694636915839844224470270942213635571712 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G022082P04LogY) * q11EdgeS003G022082P04LogP6) / ((1 : Rat) - (q11EdgeS003G022082P04LogY ^ 2)))) = N3.frac (1908086172780113237876250473815423461159808472345023903487458179464034351446344561165420467877759636890332886887838501684592064401853947520467529296875) (1293294728160379878013766759860866412437312450470932517213286682002930350194671363165668510358280611232899515593895790763347318457919922112235135471106817785856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G022082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G022082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G022082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G022082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((368197557571 : Int) * 1099511627776 - (736395115141 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G022082P04LogUp - q11EdgeS003G022082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (736395115141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (736395115141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (736395115141 : Int) = (1 : Int) * 1099511627776 * (736395115141 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G022082P04LogUp - q11EdgeS003G022082P04LogDown) / q11EdgeS003G022082P04LogDown) = N3.frac (1) (736395115141) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (61496091076594069165003984552562987785801661347992974635014163870268861772640987602269963623513977355683001677033693502995066537741736441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1293294728160379878013766759860866412437312450470932517213286682002930350194671363165668510358280611232899515593895790763347318457919922112235135471106817785856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14226242009764178658151434358469530536810436955180257689346153502032233852141384994822353613941086723561894671532853698396820503037119143234586490182174995644416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-24650989110330447974053776670376497803963099916581026260839155554578668400827304058529386527373857380056384248506842983570353827834593960 : Int) * 1293294728160379878013766759860866412437312450470932517213286682002930350194671363165668510358280611232899515593895790763347318457919922112235135471106817785856 - (1908086172780113237876250473815423461159808472345023903487458179464034351446344561165420467877759636890332886887838501684592064401853947520467529296875 : Int) * 61496091076594069165003984552562987785801661347992974635014163870268861772640987602269963623513977355683001677033693502995066537741736441) * (14226242009764178658151434358469530536810436955180257689346153502032233852141384994822353613941086723561894671532853698396820503037119143234586490182174995644416 : Int) = (-5702654136464886539930729773663073308243563937846395565255728004726981618640631396657909102241091730396015895279270258993523584051663664545122839780851423650585 : Int) * 61496091076594069165003984552562987785801661347992974635014163870268861772640987602269963623513977355683001677033693502995066537741736441 * 1293294728160379878013766759860866412437312450470932517213286682002930350194671363165668510358280611232899515593895790763347318457919922112235135471106817785856 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P04LogY) * q11EdgeS003G022082P04LogP6) / ((1 : Rat) - (q11EdgeS003G022082P04LogY ^ 2))))) = N3.frac (-5702654136464886539930729773663073308243563937846395565255728004726981618640631396657909102241091730396015895279270258993523584051663664545122839780851423650585) (14226242009764178658151434358469530536810436955180257689346153502032233852141384994822353613941086723561894671532853698396820503037119143234586490182174995644416) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G022082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14226242009764178658151434358469530536810436955180257689346153502032233852141384994822353613941086723561894671532853698396820503037119143234586490182174995644416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6783600811845864609790532283053174274831026532735947460816456557289235044546787736331154639215987550526568732992579316328439952391204425446789975253188608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5702654136464886539930729773663073308243563937846395565255728004726981618640631396657909102241091730396015895279270258993523584051663664545122839780851423650585 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14226242009764178658151434358469530536810436955180257689346153502032233852141384994822353613941086723561894671532853698396820503037119143234586490182174995644416) * (6783600811845864609790532283053174274831026532735947460816456557289235044546787736331154639215987550526568732992579316328439952391204425446789975253188608000000000000000000000 : Int) = (6684830160903021923014653020513725599754185459259829001959914297378541699892272562762722116758585758858479375481113953687469679308251562697064925327521369107487434178383964947 : Int) * 14226242009764178658151434358469530536810436955180257689346153502032233852141384994822353613941086723561894671532853698396820503037119143234586490182174995644416 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P04LogY) * q11EdgeS003G022082P04LogP6) / ((1 : Rat) - (q11EdgeS003G022082P04LogY ^ 2))))) + ((q11EdgeS003G022082P04LogK : Rat) * L2.lo)) = N3.frac (6684830160903021923014653020513725599754185459259829001959914297378541699892272562762722116758585758858479375481113953687469679308251562697064925327521369107487434178383964947) (6783600811845864609790532283053174274831026532735947460816456557289235044546787736331154639215987550526568732992579316328439952391204425446789975253188608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (61496091076594069165003984552562987785801661347992974635014163870268861772640987602269963623513977355683001677033693502995066537741736441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1293294728160379878013766759860866412437312450470932517213286682002930350194671363165668510358280611232899515593895790763347318457919922112235135471106817785856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2032320287109168379735919194067075790972919565025751098478021928861747693163054999260336230563012389080270667361836242628117214719588449033512355740310713663488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-24650989110330447974053776670376497803963099916581026260839155554578668400827304058529386527373857380056384248506842983570353827834593960 : Int) * 1293294728160379878013766759860866412437312450470932517213286682002930350194671363165668510358280611232899515593895790763347318457919922112235135471106817785856 + (1908086172780113237876250473815423461159808472345023903487458179464034351446344561165420467877759636890332886887838501684592064401853947520467529296875 : Int) * 61496091076594069165003984552562987785801661347992974635014163870268861772640987602269963623513977355683001677033693502995066537741736441) * (2032320287109168379735919194067075790972919565025751098478021928861747693163054999260336230563012389080270667361836242628117214719588449033512355740310713663488 : Int) = (-814664870640998676966891220055080412043463970332944167666457446857557381490267952119761250943120205297900554813135249637296649570091178243476570618652254159905 : Int) * 61496091076594069165003984552562987785801661347992974635014163870268861772640987602269963623513977355683001677033693502995066537741736441 * 1293294728160379878013766759860866412437312450470932517213286682002930350194671363165668510358280611232899515593895790763347318457919922112235135471106817785856 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P04LogY) * q11EdgeS003G022082P04LogP6) / ((1 : Rat) - (q11EdgeS003G022082P04LogY ^ 2))))) = N3.frac (-814664870640998676966891220055080412043463970332944167666457446857557381490267952119761250943120205297900554813135249637296649570091178243476570618652254159905) (2032320287109168379735919194067075790972919565025751098478021928861747693163054999260336230563012389080270667361836242628117214719588449033512355740310713663488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2032320287109168379735919194067075790972919565025751098478021928861747693163054999260336230563012389080270667361836242628117214719588449033512355740310713663488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (736395115141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14226242009764178658151434358469530536810436955180257689346153502032233852141384994822353613941086723561894671532853698396820503037119143234586490182174995644416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-814664870640998676966891220055080412043463970332944167666457446857557381490267952119761250943120205297900554813135249637296649570091178243476570618652254159905 : Int) * 736395115141 + (1 : Int) * 2032320287109168379735919194067075790972919565025751098478021928861747693163054999260336230563012389080270667361836242628117214719588449033512355740310713663488) * (14226242009764178658151434358469530536810436955180257689346153502032233852141384994822353613941086723561894671532853698396820503037119143234586490182174995644416 : Int) = (-5702654094467671976710670799447962581393129366692570090610968740022456898202785686467356404287261984806366123557251027090171102939588081664276038566755297123559 : Int) * 2032320287109168379735919194067075790972919565025751098478021928861747693163054999260336230563012389080270667361836242628117214719588449033512355740310713663488 * 736395115141 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P04LogY) * q11EdgeS003G022082P04LogP6) / ((1 : Rat) - (q11EdgeS003G022082P04LogY ^ 2))))) + ((q11EdgeS003G022082P04LogUp - q11EdgeS003G022082P04LogDown) / q11EdgeS003G022082P04LogDown)) = N3.frac (-5702654094467671976710670799447962581393129366692570090610968740022456898202785686467356404287261984806366123557251027090171102939588081664276038566755297123559) (14226242009764178658151434358469530536810436955180257689346153502032233852141384994822353613941086723561894671532853698396820503037119143234586490182174995644416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G022082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14226242009764178658151434358469530536810436955180257689346153502032233852141384994822353613941086723561894671532853698396820503037119143234586490182174995644416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6783600811845864609790532283053174274831026532735947460816456557289235044546787736331154639215987550526568732992579316328439952391204425446789975253188608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5702654094467671976710670799447962581393129366692570090610968740022456898202785686467356404287261984806366123557251027090171102939588081664276038566755297123559 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14226242009764178658151434358469530536810436955180257689346153502032233852141384994822353613941086723561894671532853698396820503037119143234586490182174995644416) * (6783600811845864609790532283053174274831026532735947460816456557289235044546787736331154639215987550526568732992579316328439952391204425446789975253188608000000000000000000000 : Int) = (6684830180928854367800968680148620487757886402191368792932805217357105597891338923805992783671671942205844983195719955231695501020335994477708599329296330966949777861800498413 : Int) * 14226242009764178658151434358469530536810436955180257689346153502032233852141384994822353613941086723561894671532853698396820503037119143234586490182174995644416 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P04LogY) * q11EdgeS003G022082P04LogP6) / ((1 : Rat) - (q11EdgeS003G022082P04LogY ^ 2))))) + ((q11EdgeS003G022082P04LogUp - q11EdgeS003G022082P04LogDown) / q11EdgeS003G022082P04LogDown)) + ((q11EdgeS003G022082P04LogK : Rat) * L2.hi)) = N3.frac (6684830180928854367800968680148620487757886402191368792932805217357105597891338923805992783671671942205844983195719955231695501020335994477708599329296330966949777861800498413) (6783600811845864609790532283053174274831026532735947460816456557289235044546787736331154639215987550526568732992579316328439952391204425446789975253188608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6783600811845864609790532283053174274831026532735947460816456557289235044546787736331154639215987550526568732992579316328439952391204425446789975253188608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1083502507810 : Int) * 6783600811845864609790532283053174274831026532735947460816456557289235044546787736331154639215987550526568732992579316328439952391204425446789975253188608000000000000000000000 ≤ (6684830160903021923014653020513725599754185459259829001959914297378541699892272562762722116758585758858479375481113953687469679308251562697064925327521369107487434178383964947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3635368765486092202002463575530907563716583741326473471330607818665112132544618026550673304902561523569531002456894629993380211578458923221214011874600582940610452012895567872 rfl
  have hInt115 : (6684830160903021923014653020513725599754185459259829001959914297378541699892272562762722116758585758858479375481113953687469679308251562697064925327521369107487434178383964947 : Int) * 1099511627776 < ((1083502507810 : Int)+1) * 6783600811845864609790532283053174274831026532735947460816456557289235044546787736331154639215987550526568732992579316328439952391204425446789975253188608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3148232046359772407788068707522266711114442791409473989485848738624122912002169709780481334313426026957037730535684686335059740812745502225575963378588025059389547987104432127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P04LogY) * q11EdgeS003G022082P04LogP6) / ((1 : Rat) - (q11EdgeS003G022082P04LogY ^ 2))))) + ((q11EdgeS003G022082P04LogK : Rat) * L2.lo))) = N3.frac (1083502507810) 1099511627776 := root129_rdn_cert (1083502507810 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6783600811845864609790532283053174274831026532735947460816456557289235044546787736331154639215987550526568732992579316328439952391204425446789975253188608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1083502511057 : Int)-1) * 6783600811845864609790532283053174274831026532735947460816456557289235044546787736331154639215987550526568732992579316328439952391204425446789975253188608000000000000000000000 < (6684830180928854367800968680148620487757886402191368792932805217357105597891338923805992783671671942205844983195719955231695501020335994477708599329296330966949777861800498413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2702762450245144236857128944537650337167855383159101775233573373589241492603070444183208977844116294013331716934936712262411546812446093669634567362136266469874780245734719487 rfl
  have hInt119 : (6684830180928854367800968680148620487757886402191368792932805217357105597891338923805992783671671942205844983195719955231695501020335994477708599329296330966949777861800498413 : Int) * 1099511627776 ≤ (1083502511057 : Int) * 6783600811845864609790532283053174274831026532735947460816456557289235044546787736331154639215987550526568732992579316328439952391204425446789975253188608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4080838361600720372933403338515523937663171149576845685582883183699993551943717292147945661371871256513237016057642604066028405578758331777155407891052341530125219754265280512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P04LogY) * q11EdgeS003G022082P04LogP6) / ((1 : Rat) - (q11EdgeS003G022082P04LogY ^ 2))))) + ((q11EdgeS003G022082P04LogUp - q11EdgeS003G022082P04LogDown) / q11EdgeS003G022082P04LogDown)) + ((q11EdgeS003G022082P04LogK : Rat) * L2.hi))) = N3.frac (1083502511057) 1099511627776 := root129_rup_cert (1083502511057 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G022082P04LogPositive.lo = N3.frac (541751253905) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G022082P04LogPositive.hi = N3.frac (1083502511057) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1083502507810 : Int) * 549755813888 = (541751253905 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P04LogY) * q11EdgeS003G022082P04LogP6) / ((1 : Rat) - (q11EdgeS003G022082P04LogY ^ 2))))) + ((q11EdgeS003G022082P04LogK : Rat) * L2.lo))) = q11EdgeS003G022082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1083502511057 : Int) * 1099511627776 = (1083502511057 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G022082P04LogY * q11EdgeS003G022082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P04LogY) * q11EdgeS003G022082P04LogP6) / ((1 : Rat) - (q11EdgeS003G022082P04LogY ^ 2))))) + ((q11EdgeS003G022082P04LogUp - q11EdgeS003G022082P04LogDown) / q11EdgeS003G022082P04LogDown)) + ((q11EdgeS003G022082P04LogK : Rat) * L2.hi))) = q11EdgeS003G022082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G022082P04LogValue : QI := ⟨((541751253905 : Rat) / 549755813888), ((1083502511057 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G022082P04LogValue_exact : logI q11EdgeS003G022082P04LogArgument = q11EdgeS003G022082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G022082P04LogArgument q11EdgeS003G022082P04LogK q11EdgeS003G022082P04LogPositive q11EdgeS003G022082P04LogValue q11EdgeS003G022082P04LogK_exact q11EdgeS003G022082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P04LogArgument = N3.frac (69766804072262080247010194572169457299996441) (26042205717066336838811277728069436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26042205717066336838811277728069436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26042205717066336838811277728069436024999999 rfl
  have hInt7 : (0 : Int) * 26042205717066336838811277728069436025000000 < (69766804072262080247010194572169457299996441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69766804072262080247010194572169457299996440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G022082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082P04LogPositive.lo = N3.frac (541751253905) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G022082P04LogPositive.hi = N3.frac (1083502511057) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G022082P04LogValue.lo = N3.frac (541751253905) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G022082P04LogValue.hi = N3.frac (1083502511057) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (541751253905 : Int) * 549755813888 = (541751253905 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G022082P04LogPositive.lo = q11EdgeS003G022082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1083502511057 : Int) * 1099511627776 = (1083502511057 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G022082P04LogPositive.hi = q11EdgeS003G022082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G022082P04AtanMagnitude : Rat := ((8189138566894936761979 : Rat) / 1644631753450000000000)
def q11EdgeS003G022082P04AtanReduced : Rat := ((1644631753450000000000 : Rat) / 8189138566894936761979)
def q11EdgeS003G022082P04AtanRatio : Rat := ((-1610611553094936761979 : Rat) / 34401186021029747047916)
def q11EdgeS003G022082P04AtanDown : Rat := ((-12869368293 : Rat) / 274877906944)
def q11EdgeS003G022082P04AtanUp : Rat := ((-51477473171 : Rat) / 1099511627776)
def q11EdgeS003G022082P04AtanIndex : Nat := 1
theorem q11EdgeS003G022082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G022082P04AtanArgument = q11EdgeS003G022082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G022082P04AtanArgument = N3.frac (8189138566894936761979) (1644631753450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (0 : Int) * 1644631753450000000000 ≤ (8189138566894936761979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8189138566894936761979 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G022082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G022082P04AtanMagnitude = N3.frac (8189138566894936761979) (1644631753450000000000) := rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8189138566894936761979 : Int) * 1644631753450000000000 = (8189138566894936761979 : Int) * 1644631753450000000000 := rfl
  have hBridge11 : q11EdgeS003G022082P04AtanArgument = q11EdgeS003G022082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G022082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G022082P04AtanMagnitude = q11EdgeS003G022082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G022082P04AtanMagnitude = N3.frac (8189138566894936761979) (1644631753450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (1 : Int) * 1644631753450000000000 < (8189138566894936761979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6544506813444936761978 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G022082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8189138566894936761979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8189138566894936761979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1644631753450000000000 * (8189138566894936761979 : Int) = (1644631753450000000000 : Int) * 1 * (8189138566894936761979 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G022082P04AtanMagnitude) = N3.frac (1644631753450000000000) (8189138566894936761979) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G022082P04AtanReduced = N3.frac (1644631753450000000000) (8189138566894936761979) := rfl
  have hInt14 : (8189138566894936761979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8189138566894936761979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1644631753450000000000 : Int) * 8189138566894936761979 = (1644631753450000000000 : Int) * 8189138566894936761979 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G022082P04AtanMagnitude) = q11EdgeS003G022082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G022082P04AtanIndex_exact : atIdx q11EdgeS003G022082P04AtanReduced = q11EdgeS003G022082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G022082P04AtanReduced = N3.frac (1644631753450000000000) (8189138566894936761979) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8189138566894936761979 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8189138566894936761978 rfl
  have hInt12 : (1 : Int) * 8189138566894936761979 ≤ (1644631753450000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4967915460705063238021 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G022082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8189138566894936761979 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8189138566894936761978 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1644631753450000000000 : Int) * 8 < (3 : Int) * 8189138566894936761979 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11410361673084810285936 rfl
  have hBridge25 : q11EdgeS003G022082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G022082P04AtanIndex]
theorem q11EdgeS003G022082P04AtanRatio_exact : (q11EdgeS003G022082P04AtanReduced - (q11EdgeS003G022082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G022082P04AtanReduced * ((q11EdgeS003G022082P04AtanIndex : Rat) / 4)) = q11EdgeS003G022082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G022082P04AtanReduced = N3.frac (1644631753450000000000) (8189138566894936761979) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G022082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G022082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G022082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G022082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8189138566894936761979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32756554267579747047916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1644631753450000000000 : Int) * 4 - (1 : Int) * 8189138566894936761979) * (32756554267579747047916 : Int) = (-1610611553094936761979 : Int) * 8189138566894936761979 * 4 := rfl
  have hBridge16 : (q11EdgeS003G022082P04AtanReduced - ((q11EdgeS003G022082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1610611553094936761979) (32756554267579747047916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8189138566894936761979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8189138566894936761979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1644631753450000000000 : Int) * (1 : Int) * (8189138566894936761979 : Int) = (411157938362500000000 : Int) * 8189138566894936761979 * 4 := rfl
  have hBridge22 : (q11EdgeS003G022082P04AtanReduced * ((q11EdgeS003G022082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (411157938362500000000) (8189138566894936761979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8189138566894936761979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8189138566894936761979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8189138566894936761979 + (411157938362500000000 : Int) * 1) * (8189138566894936761979 : Int) = (8600296505257436761979 : Int) * 1 * 8189138566894936761979 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G022082P04AtanReduced * ((q11EdgeS003G022082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8600296505257436761979) (8189138566894936761979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32756554267579747047916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8189138566894936761979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34401186021029747047916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8600296505257436761979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1610611553094936761979 : Int) * 8189138566894936761979 * (34401186021029747047916 : Int) = (-1610611553094936761979 : Int) * 32756554267579747047916 * (8600296505257436761979 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082P04AtanReduced - ((q11EdgeS003G022082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082P04AtanReduced * ((q11EdgeS003G022082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1610611553094936761979) (34401186021029747047916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G022082P04AtanRatio = N3.frac (-1610611553094936761979) (34401186021029747047916) := rfl
  have hInt35 : (34401186021029747047916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34401186021029747047916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1610611553094936761979 : Int) * 34401186021029747047916 = (-1610611553094936761979 : Int) * 34401186021029747047916 := rfl
  have hBridge38 : ((q11EdgeS003G022082P04AtanReduced - ((q11EdgeS003G022082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082P04AtanReduced * ((q11EdgeS003G022082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G022082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G022082P04AtanDown_exact : rdn q11EdgeS003G022082P04AtanRatio = q11EdgeS003G022082P04AtanDown := by
  have hBridge1 : q11EdgeS003G022082P04AtanRatio = N3.frac (-1610611553094936761979) (34401186021029747047916) := rfl
  have hInt2 : 0 < (34401186021029747047916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-51477473172 : Int) * 34401186021029747047916 ≤ (-1610611553094936761979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24294861645729131380848 rfl
  have hInt4 : (-1610611553094936761979 : Int) * 1099511627776 < ((-51477473172 : Int)+1) * 34401186021029747047916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10106324375300615667067 rfl
  have hBridge5 : (rdn q11EdgeS003G022082P04AtanRatio) = N3.frac (-51477473172) 1099511627776 := root129_rdn_cert (-51477473172 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082P04AtanDown = N3.frac (-12869368293) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-51477473172 : Int) * 274877906944 = (-12869368293 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G022082P04AtanRatio) = q11EdgeS003G022082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G022082P04AtanUp_exact : rup q11EdgeS003G022082P04AtanRatio = q11EdgeS003G022082P04AtanUp := by
  have hBridge1 : q11EdgeS003G022082P04AtanRatio = N3.frac (-1610611553094936761979) (34401186021029747047916) := rfl
  have hInt2 : 0 < (34401186021029747047916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-51477473171 : Int)-1) * 34401186021029747047916 < (-1610611553094936761979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24294861645729131380847 rfl
  have hInt4 : (-1610611553094936761979 : Int) * 1099511627776 ≤ (-51477473171 : Int) * 34401186021029747047916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10106324375300615667068 rfl
  have hBridge5 : (rup q11EdgeS003G022082P04AtanRatio) = N3.frac (-51477473171) 1099511627776 := root129_rup_cert (-51477473171 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082P04AtanUp = N3.frac (-51477473171) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-51477473171 : Int) * 1099511627776 = (-51477473171 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G022082P04AtanRatio) = q11EdgeS003G022082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G022082P04AtanH0 : Rat := ((947418940011773544522161553908953750899061794848542188345534075003125614342612321424653598310537975611750744444207797 : Rat) / (385 * 2 ^ 380))
def q11EdgeS003G022082P04AtanH1 : Rat := ((12531664312109001085048399072227353934609338444429793284056042410295441976158630651109192229961 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS003G022082P04AtanH2 : Rat := ((33162738825868047723875013121314139388773440130593847854181966541651717 : Rat) / (385 * 2 ^ 228))
def q11EdgeS003G022082P04AtanH3 : Rat := ((62692026766430787405661781390682993830238206871 : Rat) / (77 * 2 ^ 152))
def q11EdgeS003G022082P04AtanH4 : Rat := ((829645915222709694005855 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G022082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082P04AtanP1 : Rat := ((165620640260873733849 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G022082P04AtanP2 : Rat := ((27430196480421749586577191732318888354801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G022082P04AtanP3 : Rat := ((4543006703569015412507969945029027072281489624905901555359049 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G022082P04AtanP4 : Rat := ((752415678954541738450520152522055379319380140864052364992518129193491688459749601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G022082P04AtanP5 : Rat := ((124615566490771221204289508039903189962968064460197219318999373325285956588914690915606982160457944249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G022082P04AtanP6 : Rat := ((20638909908673011875591813542050438237253197585584537003909205616407311859126706755838913355567781404017096119971306184401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G022082P04AtanH6_exact : hsum (-q11EdgeS003G022082P04AtanDown ^ 2) 6 0 = q11EdgeS003G022082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G022082P04AtanDown = N3.frac (-12869368293) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12869368293 : Int) * (-12869368293 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165620640260873733849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P04AtanDown ^ 2) = (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) := pow_two q11EdgeS003G022082P04AtanDown
  have hBridge8 : (q11EdgeS003G022082P04AtanDown ^ 2) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P04AtanDown ^ 2)) = N3.frac (-165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G022082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G022082P04AtanH5_exact : hsum (-q11EdgeS003G022082P04AtanDown ^ 2) 5 1 = q11EdgeS003G022082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G022082P04AtanDown = N3.frac (-12869368293) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12869368293 : Int) * (-12869368293 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165620640260873733849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P04AtanDown ^ 2) = (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) := pow_two q11EdgeS003G022082P04AtanDown
  have hBridge8 : (q11EdgeS003G022082P04AtanDown ^ 2) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P04AtanDown ^ 2)) = N3.frac (-165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-165620640260873733849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P04AtanDown ^ 2)) * q11EdgeS003G022082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082P04AtanDown ^ 2)) * q11EdgeS003G022082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082P04AtanDown ^ 2)) * q11EdgeS003G022082P04AtanH6)) = q11EdgeS003G022082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P04AtanDown ^ 2) 5 0 q11EdgeS003G022082P04AtanH6 q11EdgeS003G022082P04AtanH5 q11EdgeS003G022082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c4f393680f946014 : q11EdgeS003G022082P04AtanH4 = N3.frac (829645915222709694005855) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G022082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P04AtanH4_exact : hsum (-q11EdgeS003G022082P04AtanDown ^ 2) 4 2 = q11EdgeS003G022082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G022082P04AtanDown = N3.frac (-12869368293) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12869368293 : Int) * (-12869368293 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165620640260873733849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P04AtanDown ^ 2) = (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) := pow_two q11EdgeS003G022082P04AtanDown
  have hBridge8 : (q11EdgeS003G022082P04AtanDown ^ 2) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P04AtanDown ^ 2)) = N3.frac (-165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P04AtanH4 = N3.frac (829645915222709694005855) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c4f393680f946014
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-165620640260873733849 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-165620640260873733849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P04AtanDown ^ 2)) * q11EdgeS003G022082P04AtanH5) = N3.frac (-165620640260873733849) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-165620640260873733849 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829645915222709694005855 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082P04AtanDown ^ 2)) * q11EdgeS003G022082P04AtanH5)) = N3.frac (829645915222709694005855) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829645915222709694005855 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829645915222709694005855 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082P04AtanDown ^ 2)) * q11EdgeS003G022082P04AtanH5)) = q11EdgeS003G022082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P04AtanDown ^ 2) 4 1 q11EdgeS003G022082P04AtanH5 q11EdgeS003G022082P04AtanH4 q11EdgeS003G022082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_63149dc7ab097d55 : q11EdgeS003G022082P04AtanH3 = N3.frac (62692026766430787405661781390682993830238206871) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G022082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P04AtanH3_exact : hsum (-q11EdgeS003G022082P04AtanDown ^ 2) 3 3 = q11EdgeS003G022082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G022082P04AtanDown = N3.frac (-12869368293) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12869368293 : Int) * (-12869368293 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165620640260873733849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P04AtanDown ^ 2) = (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) := pow_two q11EdgeS003G022082P04AtanDown
  have hBridge8 : (q11EdgeS003G022082P04AtanDown ^ 2) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P04AtanDown ^ 2)) = N3.frac (-165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P04AtanH3 = N3.frac (62692026766430787405661781390682993830238206871) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_63149dc7ab097d55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P04AtanH4 = N3.frac (829645915222709694005855) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c4f393680f946014
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-165620640260873733849 : Int) * (829645915222709694005855 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-15267387518778194414685895013541738657520655 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P04AtanDown ^ 2)) * q11EdgeS003G022082P04AtanH4) = N3.frac (-15267387518778194414685895013541738657520655) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-15267387518778194414685895013541738657520655 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62692026766430787405661781390682993830238206871 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082P04AtanDown ^ 2)) * q11EdgeS003G022082P04AtanH4)) = N3.frac (62692026766430787405661781390682993830238206871) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62692026766430787405661781390682993830238206871 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62692026766430787405661781390682993830238206871 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082P04AtanDown ^ 2)) * q11EdgeS003G022082P04AtanH4)) = q11EdgeS003G022082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P04AtanDown ^ 2) 3 2 q11EdgeS003G022082P04AtanH4 q11EdgeS003G022082P04AtanH3 q11EdgeS003G022082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4e1c166bfa86bb50 : q11EdgeS003G022082P04AtanH2 = N3.frac (33162738825868047723875013121314139388773440130593847854181966541651717) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G022082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P04AtanH2_exact : hsum (-q11EdgeS003G022082P04AtanDown ^ 2) 2 4 = q11EdgeS003G022082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G022082P04AtanDown = N3.frac (-12869368293) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12869368293 : Int) * (-12869368293 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165620640260873733849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P04AtanDown ^ 2) = (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) := pow_two q11EdgeS003G022082P04AtanDown
  have hBridge8 : (q11EdgeS003G022082P04AtanDown ^ 2) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P04AtanDown ^ 2)) = N3.frac (-165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P04AtanH2 = N3.frac (33162738825868047723875013121314139388773440130593847854181966541651717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4e1c166bfa86bb50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P04AtanH3 = N3.frac (62692026766430787405661781390682993830238206871) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_63149dc7ab097d55
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-165620640260873733849 : Int) * (62692026766430787405661781390682993830238206871 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-10383093612308100630949893178809120229504359595227488507536257076479 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P04AtanDown ^ 2)) * q11EdgeS003G022082P04AtanH3) = N3.frac (-10383093612308100630949893178809120229504359595227488507536257076479) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-10383093612308100630949893178809120229504359595227488507536257076479 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33162738825868047723875013121314139388773440130593847854181966541651717 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082P04AtanDown ^ 2)) * q11EdgeS003G022082P04AtanH3)) = N3.frac (33162738825868047723875013121314139388773440130593847854181966541651717) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33162738825868047723875013121314139388773440130593847854181966541651717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33162738825868047723875013121314139388773440130593847854181966541651717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082P04AtanDown ^ 2)) * q11EdgeS003G022082P04AtanH3)) = q11EdgeS003G022082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P04AtanDown ^ 2) 2 3 q11EdgeS003G022082P04AtanH3 q11EdgeS003G022082P04AtanH2 q11EdgeS003G022082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b064cb794fc33b8d : q11EdgeS003G022082P04AtanH1 = N3.frac (12531664312109001085048399072227353934609338444429793284056042410295441976158630651109192229961) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G022082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P04AtanH1_exact : hsum (-q11EdgeS003G022082P04AtanDown ^ 2) 1 5 = q11EdgeS003G022082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G022082P04AtanDown = N3.frac (-12869368293) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12869368293 : Int) * (-12869368293 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165620640260873733849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P04AtanDown ^ 2) = (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) := pow_two q11EdgeS003G022082P04AtanDown
  have hBridge8 : (q11EdgeS003G022082P04AtanDown ^ 2) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P04AtanDown ^ 2)) = N3.frac (-165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P04AtanH1 = N3.frac (12531664312109001085048399072227353934609338444429793284056042410295441976158630651109192229961) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b064cb794fc33b8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P04AtanH2 = N3.frac (33162738825868047723875013121314139388773440130593847854181966541651717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4e1c166bfa86bb50
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-165620640260873733849 : Int) * (33162738825868047723875013121314139388773440130593847854181966541651717 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-5492434037144402121742122791471845822568953517458006620860919242515610127841152993511868733 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P04AtanDown ^ 2)) * q11EdgeS003G022082P04AtanH2) = N3.frac (-5492434037144402121742122791471845822568953517458006620860919242515610127841152993511868733) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-5492434037144402121742122791471845822568953517458006620860919242515610127841152993511868733 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12531664312109001085048399072227353934609338444429793284056042410295441976158630651109192229961 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082P04AtanDown ^ 2)) * q11EdgeS003G022082P04AtanH2)) = N3.frac (12531664312109001085048399072227353934609338444429793284056042410295441976158630651109192229961) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12531664312109001085048399072227353934609338444429793284056042410295441976158630651109192229961 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12531664312109001085048399072227353934609338444429793284056042410295441976158630651109192229961 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082P04AtanDown ^ 2)) * q11EdgeS003G022082P04AtanH2)) = q11EdgeS003G022082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P04AtanDown ^ 2) 1 4 q11EdgeS003G022082P04AtanH2 q11EdgeS003G022082P04AtanH1 q11EdgeS003G022082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9a2ae273a7c8fa2d : q11EdgeS003G022082P04AtanH0 = N3.frac (947418940011773544522161553908953750899061794848542188345534075003125614342612321424653598310537975611750744444207797) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G022082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P04AtanH0_exact : hsum (-q11EdgeS003G022082P04AtanDown ^ 2) 0 6 = q11EdgeS003G022082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G022082P04AtanDown = N3.frac (-12869368293) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12869368293 : Int) * (-12869368293 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165620640260873733849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P04AtanDown ^ 2) = (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) := pow_two q11EdgeS003G022082P04AtanDown
  have hBridge8 : (q11EdgeS003G022082P04AtanDown ^ 2) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P04AtanDown ^ 2)) = N3.frac (-165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P04AtanH0 = N3.frac (947418940011773544522161553908953750899061794848542188345534075003125614342612321424653598310537975611750744444207797) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9a2ae273a7c8fa2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P04AtanH1 = N3.frac (12531664312109001085048399072227353934609338444429793284056042410295441976158630651109192229961) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b064cb794fc33b8d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-165620640260873733849 : Int) * (12531664312109001085048399072227353934609338444429793284056042410295441976158630651109192229961 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-691834088968611523302848500751956285669431347032622101971735036537065784039308912502183447630306995158741572549963 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P04AtanDown ^ 2)) * q11EdgeS003G022082P04AtanH1) = N3.frac (-691834088968611523302848500751956285669431347032622101971735036537065784039308912502183447630306995158741572549963) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-691834088968611523302848500751956285669431347032622101971735036537065784039308912502183447630306995158741572549963 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947418940011773544522161553908953750899061794848542188345534075003125614342612321424653598310537975611750744444207797 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082P04AtanDown ^ 2)) * q11EdgeS003G022082P04AtanH1)) = N3.frac (947418940011773544522161553908953750899061794848542188345534075003125614342612321424653598310537975611750744444207797) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947418940011773544522161553908953750899061794848542188345534075003125614342612321424653598310537975611750744444207797 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947418940011773544522161553908953750899061794848542188345534075003125614342612321424653598310537975611750744444207797 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082P04AtanDown ^ 2)) * q11EdgeS003G022082P04AtanH1)) = q11EdgeS003G022082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P04AtanDown ^ 2) 0 5 q11EdgeS003G022082P04AtanH1 q11EdgeS003G022082P04AtanH0 q11EdgeS003G022082P04AtanH1_exact hBridge33
theorem q11EdgeS003G022082P04AtanP0_exact : (q11EdgeS003G022082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G022082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G022082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9a8906a1452a83d8 : q11EdgeS003G022082P04AtanP1 = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G022082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P04AtanP1_exact : (q11EdgeS003G022082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G022082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G022082P04AtanP1 = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9a8906a1452a83d8
  have hBridge2 : q11EdgeS003G022082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082P04AtanDown = N3.frac (-12869368293) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12869368293 : Int) * (-12869368293 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165620640260873733849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P04AtanDown ^ 2) = (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) := pow_two q11EdgeS003G022082P04AtanDown
  have hBridge10 : (q11EdgeS003G022082P04AtanDown ^ 2) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (165620640260873733849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165620640260873733849 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P04AtanP0 * (q11EdgeS003G022082P04AtanDown ^ 2)) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165620640260873733849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (165620640260873733849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P04AtanP0 * (q11EdgeS003G022082P04AtanDown ^ 2)) = q11EdgeS003G022082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P04AtanDown ^ 2) 0 q11EdgeS003G022082P04AtanP0 q11EdgeS003G022082P04AtanP1 q11EdgeS003G022082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_251ff966b31f613d : q11EdgeS003G022082P04AtanP2 = N3.frac (27430196480421749586577191732318888354801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G022082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P04AtanP2_exact : (q11EdgeS003G022082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G022082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G022082P04AtanP2 = N3.frac (27430196480421749586577191732318888354801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_251ff966b31f613d
  have hBridge2 : q11EdgeS003G022082P04AtanP1 = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9a8906a1452a83d8
  have hBridge3 : q11EdgeS003G022082P04AtanDown = N3.frac (-12869368293) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12869368293 : Int) * (-12869368293 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165620640260873733849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P04AtanDown ^ 2) = (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) := pow_two q11EdgeS003G022082P04AtanDown
  have hBridge10 : (q11EdgeS003G022082P04AtanDown ^ 2) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (165620640260873733849 : Int) * (165620640260873733849 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (27430196480421749586577191732318888354801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P04AtanP1 * (q11EdgeS003G022082P04AtanDown ^ 2)) = N3.frac (27430196480421749586577191732318888354801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27430196480421749586577191732318888354801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (27430196480421749586577191732318888354801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P04AtanP1 * (q11EdgeS003G022082P04AtanDown ^ 2)) = q11EdgeS003G022082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P04AtanDown ^ 2) 1 q11EdgeS003G022082P04AtanP1 q11EdgeS003G022082P04AtanP2 q11EdgeS003G022082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_794f06eca06b49ce : q11EdgeS003G022082P04AtanP3 = N3.frac (4543006703569015412507969945029027072281489624905901555359049) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G022082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P04AtanP3_exact : (q11EdgeS003G022082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G022082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G022082P04AtanP3 = N3.frac (4543006703569015412507969945029027072281489624905901555359049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_794f06eca06b49ce
  have hBridge2 : q11EdgeS003G022082P04AtanP2 = N3.frac (27430196480421749586577191732318888354801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_251ff966b31f613d
  have hBridge3 : q11EdgeS003G022082P04AtanDown = N3.frac (-12869368293) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12869368293 : Int) * (-12869368293 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165620640260873733849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P04AtanDown ^ 2) = (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) := pow_two q11EdgeS003G022082P04AtanDown
  have hBridge10 : (q11EdgeS003G022082P04AtanDown ^ 2) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27430196480421749586577191732318888354801 : Int) * (165620640260873733849 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (4543006703569015412507969945029027072281489624905901555359049 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P04AtanP2 * (q11EdgeS003G022082P04AtanDown ^ 2)) = N3.frac (4543006703569015412507969945029027072281489624905901555359049) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4543006703569015412507969945029027072281489624905901555359049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (4543006703569015412507969945029027072281489624905901555359049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P04AtanP2 * (q11EdgeS003G022082P04AtanDown ^ 2)) = q11EdgeS003G022082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P04AtanDown ^ 2) 2 q11EdgeS003G022082P04AtanP2 q11EdgeS003G022082P04AtanP3 q11EdgeS003G022082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_524600586c22184e : q11EdgeS003G022082P04AtanP4 = N3.frac (752415678954541738450520152522055379319380140864052364992518129193491688459749601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G022082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P04AtanP4_exact : (q11EdgeS003G022082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G022082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G022082P04AtanP4 = N3.frac (752415678954541738450520152522055379319380140864052364992518129193491688459749601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_524600586c22184e
  have hBridge2 : q11EdgeS003G022082P04AtanP3 = N3.frac (4543006703569015412507969945029027072281489624905901555359049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_794f06eca06b49ce
  have hBridge3 : q11EdgeS003G022082P04AtanDown = N3.frac (-12869368293) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12869368293 : Int) * (-12869368293 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165620640260873733849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P04AtanDown ^ 2) = (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) := pow_two q11EdgeS003G022082P04AtanDown
  have hBridge10 : (q11EdgeS003G022082P04AtanDown ^ 2) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4543006703569015412507969945029027072281489624905901555359049 : Int) * (165620640260873733849 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (752415678954541738450520152522055379319380140864052364992518129193491688459749601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P04AtanP3 * (q11EdgeS003G022082P04AtanDown ^ 2)) = N3.frac (752415678954541738450520152522055379319380140864052364992518129193491688459749601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (752415678954541738450520152522055379319380140864052364992518129193491688459749601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (752415678954541738450520152522055379319380140864052364992518129193491688459749601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P04AtanP3 * (q11EdgeS003G022082P04AtanDown ^ 2)) = q11EdgeS003G022082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P04AtanDown ^ 2) 3 q11EdgeS003G022082P04AtanP3 q11EdgeS003G022082P04AtanP4 q11EdgeS003G022082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a77d9d60ac2dec34 : q11EdgeS003G022082P04AtanP5 = N3.frac (124615566490771221204289508039903189962968064460197219318999373325285956588914690915606982160457944249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G022082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P04AtanP5_exact : (q11EdgeS003G022082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G022082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G022082P04AtanP5 = N3.frac (124615566490771221204289508039903189962968064460197219318999373325285956588914690915606982160457944249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a77d9d60ac2dec34
  have hBridge2 : q11EdgeS003G022082P04AtanP4 = N3.frac (752415678954541738450520152522055379319380140864052364992518129193491688459749601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_524600586c22184e
  have hBridge3 : q11EdgeS003G022082P04AtanDown = N3.frac (-12869368293) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12869368293 : Int) * (-12869368293 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165620640260873733849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P04AtanDown ^ 2) = (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) := pow_two q11EdgeS003G022082P04AtanDown
  have hBridge10 : (q11EdgeS003G022082P04AtanDown ^ 2) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (752415678954541738450520152522055379319380140864052364992518129193491688459749601 : Int) * (165620640260873733849 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (124615566490771221204289508039903189962968064460197219318999373325285956588914690915606982160457944249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P04AtanP4 * (q11EdgeS003G022082P04AtanDown ^ 2)) = N3.frac (124615566490771221204289508039903189962968064460197219318999373325285956588914690915606982160457944249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124615566490771221204289508039903189962968064460197219318999373325285956588914690915606982160457944249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (124615566490771221204289508039903189962968064460197219318999373325285956588914690915606982160457944249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P04AtanP4 * (q11EdgeS003G022082P04AtanDown ^ 2)) = q11EdgeS003G022082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P04AtanDown ^ 2) 4 q11EdgeS003G022082P04AtanP4 q11EdgeS003G022082P04AtanP5 q11EdgeS003G022082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e89af0dcefeafc6a : q11EdgeS003G022082P04AtanP6 = N3.frac (20638909908673011875591813542050438237253197585584537003909205616407311859126706755838913355567781404017096119971306184401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G022082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P04AtanP6_exact : (q11EdgeS003G022082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G022082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G022082P04AtanP6 = N3.frac (20638909908673011875591813542050438237253197585584537003909205616407311859126706755838913355567781404017096119971306184401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e89af0dcefeafc6a
  have hBridge2 : q11EdgeS003G022082P04AtanP5 = N3.frac (124615566490771221204289508039903189962968064460197219318999373325285956588914690915606982160457944249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a77d9d60ac2dec34
  have hBridge3 : q11EdgeS003G022082P04AtanDown = N3.frac (-12869368293) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12869368293 : Int) * (-12869368293 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (165620640260873733849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P04AtanDown ^ 2) = (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanDown) := pow_two q11EdgeS003G022082P04AtanDown
  have hBridge10 : (q11EdgeS003G022082P04AtanDown ^ 2) = N3.frac (165620640260873733849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (124615566490771221204289508039903189962968064460197219318999373325285956588914690915606982160457944249 : Int) * (165620640260873733849 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (20638909908673011875591813542050438237253197585584537003909205616407311859126706755838913355567781404017096119971306184401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P04AtanP5 * (q11EdgeS003G022082P04AtanDown ^ 2)) = N3.frac (20638909908673011875591813542050438237253197585584537003909205616407311859126706755838913355567781404017096119971306184401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20638909908673011875591813542050438237253197585584537003909205616407311859126706755838913355567781404017096119971306184401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (20638909908673011875591813542050438237253197585584537003909205616407311859126706755838913355567781404017096119971306184401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P04AtanP5 * (q11EdgeS003G022082P04AtanDown ^ 2)) = q11EdgeS003G022082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P04AtanDown ^ 2) 5 q11EdgeS003G022082P04AtanP5 q11EdgeS003G022082P04AtanP6 q11EdgeS003G022082P04AtanP5_exact hBridge19
def q11EdgeS003G022082P04AtanSeries : QI := ⟨((-11976290309415061514279532497582107617258684706287870390814045316317003096332755767636785497521123473280073168048506343458646743232002318775779046082933 : Rat) / (5005 * 2 ^ 494)), ((-11976290309182240329593669457216159967969614821351124306067627031242574476051565576698771418551023559226743224365037312363995041171452568101819939403403 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS003G022082P04AtanShifted : QI := ⟨((4838528110898521926593820713710358917296346676596246113222402574310951667522410316343342601285360126916115492145285530430248050278587798297352591800599213389892166299 : Rat) / (477313995361328125 * 2 ^ 494)), ((4838528110920725485057665183747075720717922254900173321612428900975719097113714259164778530160712847525116785953394573377448117083461831560582390423794850831264767333 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS003G022082P04AtanPositive : QI := ⟨((33509399913842303881629223067069783512875741672568693711921790507510927240833703458028132822718571891119305682254966586070098046216767769847633920412770220088402780827 : Rat) / (477313995361328125 * 2 ^ 494)), ((33509399913864507440215132783155965481282199236303205274688939753738492956441023655403670201225119353358792382671144201795852283258068679263924009022488028373197118821 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS003G022082P04AtanValue : QI := ⟨((1509191847699 : Rat) / 1099511627776), ((1509191847701 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_59a9b2e950d5f95f : q11EdgeS003G022082P04AtanSeries.lo = N3.frac (-11976290309415061514279532497582107617258684706287870390814045316317003096332755767636785497521123473280073168048506343458646743232002318775779046082933) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G022082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36d081be8d6a0701 : q11EdgeS003G022082P04AtanSeries.hi = N3.frac (-11976290309182240329593669457216159967969614821351124306067627031242574476051565576698771418551023559226743224365037312363995041171452568101819939403403) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G022082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P04AtanSeries_exact : atser q11EdgeS003G022082P04AtanRatio = q11EdgeS003G022082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G022082P04AtanRatio q11EdgeS003G022082P04AtanDown q11EdgeS003G022082P04AtanUp q11EdgeS003G022082P04AtanH0 q11EdgeS003G022082P04AtanP6 q11EdgeS003G022082P04AtanSeries
    q11EdgeS003G022082P04AtanDown_exact q11EdgeS003G022082P04AtanUp_exact q11EdgeS003G022082P04AtanH0_exact q11EdgeS003G022082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P04AtanDown = N3.frac (-12869368293) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G022082P04AtanUp = N3.frac (-51477473171) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082P04AtanH0 = N3.frac (947418940011773544522161553908953750899061794848542188345534075003125614342612321424653598310537975611750744444207797) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9a2ae273a7c8fa2d
  have hBridge7 : q11EdgeS003G022082P04AtanP6 = N3.frac (20638909908673011875591813542050438237253197585584537003909205616407311859126706755838913355567781404017096119971306184401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e89af0dcefeafc6a
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-12869368293 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12869368292 rfl
  have hBridge11 : q11EdgeS003G022082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-12869368293 : Int) * (947418940011773544522161553908953750899061794848542188345534075003125614342612321424653598310537975611750744444207797 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-12192683266775187500569729737699499610623806106071499575966850352996308657116961048133561606605995791110272308769433730215180521 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanH0) = N3.frac (-12192683266775187500569729737699499610623806106071499575966850352996308657116961048133561606605995791110272308769433730215180521) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G022082P04AtanDown) = N3.frac (12869368293) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12869368293) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12869368293 : Int) * (20638909908673011875591813542050438237253197585584537003909205616407311859126706755838913355567781404017096119971306184401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (265609732780759984736553745808431932057261112420785794389194347810609779813208122593102204153718241013212639636292051879325040597493 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G022082P04AtanDown) * q11EdgeS003G022082P04AtanP6) = N3.frac (265609732780759984736553745808431932057261112420785794389194347810609779813208122593102204153718241013212639636292051879325040597493) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (265609732780759984736553745808431932057261112420785794389194347810609779813208122593102204153718241013212639636292051879325040597493 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (265609732780759984736553745808431932057261112420785794389194347810609779813208122593102204153718241013212639636292051879325040597493 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G022082P04AtanDown) * q11EdgeS003G022082P04AtanP6) / (13 : Rat)) = N3.frac (265609732780759984736553745808431932057261112420785794389194347810609779813208122593102204153718241013212639636292051879325040597493) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-12192683266775187500569729737699499610623806106071499575966850352996308657116961048133561606605995791110272308769433730215180521 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (265609732780759984736553745808431932057261112420785794389194347810609779813208122593102204153718241013212639636292051879325040597493 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-11976290309415061514279532497582107617258684706287870390814045316317003096332755767636785497521123473280073168048506343458646743232002318775779046082933 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanH0) - (((-q11EdgeS003G022082P04AtanDown) * q11EdgeS003G022082P04AtanP6) / (13 : Rat))) = N3.frac (-11976290309415061514279532497582107617258684706287870390814045316317003096332755767636785497521123473280073168048506343458646743232002318775779046082933) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-12192683266775187500569729737699499610623806106071499575966850352996308657116961048133561606605995791110272308769433730215180521 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (265609732780759984736553745808431932057261112420785794389194347810609779813208122593102204153718241013212639636292051879325040597493 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-11976290309415061309760038256396919370112300433795282706722988752311941416653107953467255041350869076591375969685460763284914223287122371695497786013323 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanH0) + (((-q11EdgeS003G022082P04AtanDown) * q11EdgeS003G022082P04AtanP6) / (13 : Rat))) = N3.frac (-11976290309415061309760038256396919370112300433795282706722988752311941416653107953467255041350869076591375969685460763284914223287122371695497786013323) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-51477473171 : Int) * 274877906944 - (-12869368293 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G022082P04AtanUp - q11EdgeS003G022082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-11976290309415061309760038256396919370112300433795282706722988752311941416653107953467255041350869076591375969685460763284914223287122371695497786013323 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-11976290309182240329593669457216159967969614821351124306067627031242574476051565576698771418551023559226743224365037312363995041171452568101819939403403 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanH0) + (((-q11EdgeS003G022082P04AtanDown) * q11EdgeS003G022082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G022082P04AtanUp - q11EdgeS003G022082P04AtanDown)) = N3.frac (-11976290309182240329593669457216159967969614821351124306067627031242574476051565576698771418551023559226743224365037312363995041171452568101819939403403) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G022082P04AtanSeries.lo = N3.frac (-11976290309415061514279532497582107617258684706287870390814045316317003096332755767636785497521123473280073168048506343458646743232002318775779046082933) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_59a9b2e950d5f95f
  have hBridge53 : q11EdgeS003G022082P04AtanSeries.hi = N3.frac (-11976290309182240329593669457216159967969614821351124306067627031242574476051565576698771418551023559226743224365037312363995041171452568101819939403403) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36d081be8d6a0701
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-11976290309415061514279532497582107617258684706287870390814045316317003096332755767636785497521123473280073168048506343458646743232002318775779046082933 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-11976290309415061514279532497582107617258684706287870390814045316317003096332755767636785497521123473280073168048506343458646743232002318775779046082933 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanH0) - (((-q11EdgeS003G022082P04AtanDown) * q11EdgeS003G022082P04AtanP6) / (13 : Rat))) = q11EdgeS003G022082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-11976290309182240329593669457216159967969614821351124306067627031242574476051565576698771418551023559226743224365037312363995041171452568101819939403403 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-11976290309182240329593669457216159967969614821351124306067627031242574476051565576698771418551023559226743224365037312363995041171452568101819939403403 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G022082P04AtanDown * q11EdgeS003G022082P04AtanH0) + (((-q11EdgeS003G022082P04AtanDown) * q11EdgeS003G022082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G022082P04AtanUp - q11EdgeS003G022082P04AtanDown)) = q11EdgeS003G022082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9a0fdf7efd4958a9 : q11EdgeS003G022082P04AtanShifted.lo = N3.frac (4838528110898521926593820713710358917296346676596246113222402574310951667522410316343342601285360126916115492145285530430248050278587798297352591800599213389892166299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G022082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90a971a444458075 : q11EdgeS003G022082P04AtanShifted.hi = N3.frac (4838528110920725485057665183747075720717922254900173321612428900975719097113714259164778530160712847525116785953394573377448117083461831560582390423794850831264767333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G022082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P04AtanShifted_exact : atanS q11EdgeS003G022082P04AtanReduced = q11EdgeS003G022082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G022082P04AtanReduced q11EdgeS003G022082P04AtanRatio q11EdgeS003G022082P04AtanIndex q11EdgeS003G022082P04AtanSeries q11EdgeS003G022082P04AtanShifted
    q11EdgeS003G022082P04AtanIndex_exact q11EdgeS003G022082P04AtanRatio_exact q11EdgeS003G022082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G022082P04AtanSeries.lo = N3.frac (-11976290309415061514279532497582107617258684706287870390814045316317003096332755767636785497521123473280073168048506343458646743232002318775779046082933) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_59a9b2e950d5f95f
  have hBridge9 : q11EdgeS003G022082P04AtanSeries.hi = N3.frac (-11976290309182240329593669457216159967969614821351124306067627031242574476051565576698771418551023559226743224365037312363995041171452568101819939403403) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36d081be8d6a0701
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-11976290309415061514279532497582107617258684706287870390814045316317003096332755767636785497521123473280073168048506343458646743232002318775779046082933 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (4838528110898521926593820713710358917296346676596246113222402574310951667522410316343342601285360126916115492145285530430248050278587798297352591800599213389892166299 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G022082P04AtanSeries.lo) = N3.frac (4838528110898521926593820713710358917296346676596246113222402574310951667522410316343342601285360126916115492145285530430248050278587798297352591800599213389892166299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-11976290309182240329593669457216159967969614821351124306067627031242574476051565576698771418551023559226743224365037312363995041171452568101819939403403 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (4838528110920725485057665183747075720717922254900173321612428900975719097113714259164778530160712847525116785953394573377448117083461831560582390423794850831264767333 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G022082P04AtanSeries.hi) = N3.frac (4838528110920725485057665183747075720717922254900173321612428900975719097113714259164778530160712847525116785953394573377448117083461831560582390423794850831264767333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G022082P04AtanShifted.lo = N3.frac (4838528110898521926593820713710358917296346676596246113222402574310951667522410316343342601285360126916115492145285530430248050278587798297352591800599213389892166299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9a0fdf7efd4958a9
  have hBridge21 : q11EdgeS003G022082P04AtanShifted.hi = N3.frac (4838528110920725485057665183747075720717922254900173321612428900975719097113714259164778530160712847525116785953394573377448117083461831560582390423794850831264767333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_90a971a444458075
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (4838528110898521926593820713710358917296346676596246113222402574310951667522410316343342601285360126916115492145285530430248050278587798297352591800599213389892166299 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (4838528110898521926593820713710358917296346676596246113222402574310951667522410316343342601285360126916115492145285530430248050278587798297352591800599213389892166299 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G022082P04AtanSeries.lo) = q11EdgeS003G022082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (4838528110920725485057665183747075720717922254900173321612428900975719097113714259164778530160712847525116785953394573377448117083461831560582390423794850831264767333 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (4838528110920725485057665183747075720717922254900173321612428900975719097113714259164778530160712847525116785953394573377448117083461831560582390423794850831264767333 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G022082P04AtanSeries.hi) = q11EdgeS003G022082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G022082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4fd8cbfa23704201 : q11EdgeS003G022082P04AtanPositive.lo = N3.frac (33509399913842303881629223067069783512875741672568693711921790507510927240833703458028132822718571891119305682254966586070098046216767769847633920412770220088402780827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G022082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d06839384b96b3e9 : q11EdgeS003G022082P04AtanPositive.hi = N3.frac (33509399913864507440215132783155965481282199236303205274688939753738492956441023655403670201225119353358792382671144201795852283258068679263924009022488028373197118821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G022082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P04AtanPositive_exact : atanP q11EdgeS003G022082P04AtanMagnitude = q11EdgeS003G022082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G022082P04AtanMagnitude q11EdgeS003G022082P04AtanReduced q11EdgeS003G022082P04AtanShifted q11EdgeS003G022082P04AtanPositive
    q11EdgeS003G022082P04AtanReduced_exact q11EdgeS003G022082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P04AtanMagnitude = N3.frac (8189138566894936761979) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (1 : Int) * 1644631753450000000000 < (8189138566894936761979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6544506813444936761978 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G022082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G022082P04AtanShifted.lo = N3.frac (4838528110898521926593820713710358917296346676596246113222402574310951667522410316343342601285360126916115492145285530430248050278587798297352591800599213389892166299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9a0fdf7efd4958a9
  have hBridge24 : q11EdgeS003G022082P04AtanShifted.hi = N3.frac (4838528110920725485057665183747075720717922254900173321612428900975719097113714259164778530160712847525116785953394573377448117083461831560582390423794850831264767333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_90a971a444458075
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (4838528110920725485057665183747075720717922254900173321612428900975719097113714259164778530160712847525116785953394573377448117083461831560582390423794850831264767333 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (33509399913842303881629223067069783512875741672568693711921790507510927240833703458028132822718571891119305682254966586070098046216767769847633920412770220088402780827 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082P04AtanShifted.hi) = N3.frac (33509399913842303881629223067069783512875741672568693711921790507510927240833703458028132822718571891119305682254966586070098046216767769847633920412770220088402780827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (4838528110898521926593820713710358917296346676596246113222402574310951667522410316343342601285360126916115492145285530430248050278587798297352591800599213389892166299 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (33509399913864507440215132783155965481282199236303205274688939753738492956441023655403670201225119353358792382671144201795852283258068679263924009022488028373197118821 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082P04AtanShifted.lo) = N3.frac (33509399913864507440215132783155965481282199236303205274688939753738492956441023655403670201225119353358792382671144201795852283258068679263924009022488028373197118821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G022082P04AtanPositive.lo = N3.frac (33509399913842303881629223067069783512875741672568693711921790507510927240833703458028132822718571891119305682254966586070098046216767769847633920412770220088402780827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4fd8cbfa23704201
  have hBridge46 : q11EdgeS003G022082P04AtanPositive.hi = N3.frac (33509399913864507440215132783155965481282199236303205274688939753738492956441023655403670201225119353358792382671144201795852283258068679263924009022488028373197118821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d06839384b96b3e9
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (33509399913842303881629223067069783512875741672568693711921790507510927240833703458028132822718571891119305682254966586070098046216767769847633920412770220088402780827 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (33509399913842303881629223067069783512875741672568693711921790507510927240833703458028132822718571891119305682254966586070098046216767769847633920412770220088402780827 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082P04AtanShifted.hi) = q11EdgeS003G022082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (33509399913864507440215132783155965481282199236303205274688939753738492956441023655403670201225119353358792382671144201795852283258068679263924009022488028373197118821 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (33509399913864507440215132783155965481282199236303205274688939753738492956441023655403670201225119353358792382671144201795852283258068679263924009022488028373197118821 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082P04AtanShifted.lo) = q11EdgeS003G022082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G022082P04AtanValue_exact : atanI q11EdgeS003G022082P04AtanArgument = q11EdgeS003G022082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G022082P04AtanArgument q11EdgeS003G022082P04AtanMagnitude q11EdgeS003G022082P04AtanPositive q11EdgeS003G022082P04AtanValue
    q11EdgeS003G022082P04AtanMagnitude_exact q11EdgeS003G022082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P04AtanArgument = N3.frac (8189138566894936761979) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (0 : Int) * 1644631753450000000000 ≤ (8189138566894936761979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8189138566894936761979 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G022082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082P04AtanPositive.lo = N3.frac (33509399913842303881629223067069783512875741672568693711921790507510927240833703458028132822718571891119305682254966586070098046216767769847633920412770220088402780827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4fd8cbfa23704201
  have hBridge10 : q11EdgeS003G022082P04AtanPositive.hi = N3.frac (33509399913864507440215132783155965481282199236303205274688939753738492956441023655403670201225119353358792382671144201795852283258068679263924009022488028373197118821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d06839384b96b3e9
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1509191847699 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (33509399913842303881629223067069783512875741672568693711921790507510927240833703458028132822718571891119305682254966586070098046216767769847633920412770220088402780827 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20627156606206078675464915287706735105101523304734554573426739156730818417955074091967878878661921140110769882483074014887044728106018902725567498857516167019733450752 rfl
  have hInt13 : (33509399913842303881629223067069783512875741672568693711921790507510927240833703458028132822718571891119305682254966586070098046216767769847633920412770220088402780827 : Int) * 1099511627776 < ((1509191847699 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3785892603686954321511481798410135770323060607825102629776511754089471508283874234129202442951793415600064164802301215725013269198415265958779893142483832980266549247 rfl
  have hBridge14 : (rdn q11EdgeS003G022082P04AtanPositive.lo) = N3.frac (1509191847699) 1099511627776 := root129_rdn_cert (1509191847699 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1509191847701 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (33509399913864507440215132783155965481282199236303205274688939753738492956441023655403670201225119353358792382671144201795852283258068679263924009022488028373197118821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20627178239526418350180466185113824921277013278576759949025695535325447129334831970336633637788122901694642745756355558884703783735826072327324266086837324190995972095 rfl
  have hInt17 : (33509399913864507440215132783155965481282199236303205274688939753738492956441023655403670201225119353358792382671144201795852283258068679263924009022488028373197118821 : Int) * 1099511627776 ≤ (1509191847701 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3785870970366614646795930901003045954147570633982897254177555375494842796904116355760447683825591654016191301529019671727354213568608096357023125913162675809004027904 rfl
  have hBridge18 : (rup q11EdgeS003G022082P04AtanPositive.hi) = N3.frac (1509191847701) 1099511627776 := root129_rup_cert (1509191847701 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G022082P04AtanValue.lo = N3.frac (1509191847699) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G022082P04AtanValue.hi = N3.frac (1509191847701) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1509191847699 : Int) * 1099511627776 = (1509191847699 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G022082P04AtanPositive.lo) = q11EdgeS003G022082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1509191847701 : Int) * 1099511627776 = (1509191847701 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G022082P04AtanPositive.hi) = q11EdgeS003G022082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G022082P04 : EV := ⟨⟨((-204335510371 : Rat) / 549755813888), ((-408671018135 : Rat) / 1099511627776)⟩, ⟨((541751253905 : Rat) / 1099511627776), ((1083502511057 : Rat) / 2199023255552)⟩, ⟨((1509191847699 : Rat) / 1099511627776), ((1509191847701 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G022082P04AtU_exact : edge q11EdgeS003G022082P04U q11EdgeS003G022082Y = q11EdgeS003G022082P04 := by
  refine q11Edge082_exact q11EdgeS003G022082P04U q11EdgeS003G022082Y q11EdgeS003G022082P04LogArgument q11EdgeS003G022082P04AtanArgument q11EdgeS003G022082P04LogValue q11EdgeS003G022082P04AtanValue q11EdgeS003G022082P04
    q11EdgeS003G022082P04LogArgument_exact q11EdgeS003G022082P04AtanArgument_exact q11EdgeS003G022082P04LogValue_exact q11EdgeS003G022082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P04U = N3.frac (8189138566894936761979) (5103156446461967605000) := rfl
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
  have hInt18 : (0 : Int) * 5103156446461967605000 ≤ (8189138566894936761979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8189138566894936761979 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G022082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1020631289292393521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020631289292393520 rfl
  have hInt22 : (0 : Int) * 1020631289292393521 ≤ (328926350690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328926350690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G022082P04LogValue.lo = N3.frac (541751253905) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G022082P04LogValue.hi = N3.frac (1083502511057) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (541751253905 : Int) * (1099511627776 : Int) = (541751253905 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P04LogValue.lo) = N3.frac (541751253905) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1083502511057 : Int) * (2199023255552 : Int) = (1083502511057 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P04LogValue.hi) = N3.frac (1083502511057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G022082P04AtanValue.lo = N3.frac (1509191847699) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G022082P04AtanValue.hi = N3.frac (1509191847701) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((541751253905 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-557760373871 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P04LogValue.lo) - (1 : Rat)) = N3.frac (-557760373871) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8189138566894936761979 : Int) * (-557760373871 : Int) * (5610979851244985797449330196480000 : Int) = (-4567576988752745071938309177850709 : Int) * 5103156446461967605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4567576988752745071938309177850709) (5610979851244985797449330196480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (328926350690000000 : Int) * (1509191847699 : Int) * (8767156017570290308514578432 : Int) = (3878226304333830809080546875 : Int) * 1020631289292393521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G022082Y * q11EdgeS003G022082P04AtanValue.lo) = N3.frac (3878226304333830809080546875) (8767156017570290308514578432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8767156017570290308514578432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5610979851244985797449330196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4567576988752745071938309177850709 : Int) * 8767156017570290308514578432 + (3878226304333830809080546875 : Int) * 5610979851244985797449330196480000) * (5610979851244985797449330196480000 : Int) = (-2085512153979093354126759177850709 : Int) * 5610979851244985797449330196480000 * 8767156017570290308514578432 := rfl
  have hBridge57 : ((q11EdgeS003G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P04AtanValue.lo)) = N3.frac (-2085512153979093354126759177850709) (5610979851244985797449330196480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1083502511057 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1115520744495 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1115520744495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2244391940497994318979732078592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8189138566894936761979 : Int) * (-1115520744495 : Int) * (2244391940497994318979732078592000 : Int) = (-1827030790183071443433751737911121 : Int) * 5103156446461967605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P04LogValue.hi) - (1 : Rat))) = N3.frac (-1827030790183071443433751737911121) (2244391940497994318979732078592000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (213833073599275373378404352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (328926350690000000 : Int) * (1509191847701 : Int) * (213833073599275373378404352 : Int) = (94590885471682202031953125 : Int) * 1020631289292393521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G022082Y * q11EdgeS003G022082P04AtanValue.hi) = N3.frac (94590885471682202031953125) (213833073599275373378404352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2244391940497994318979732078592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (213833073599275373378404352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2244391940497994318979732078592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1827030790183071443433751737911121 : Int) * 213833073599275373378404352 + (94590885471682202031953125 : Int) * 2244391940497994318979732078592000) * (2244391940497994318979732078592000 : Int) = (-834204856272295050906371737911121 : Int) * 2244391940497994318979732078592000 * 213833073599275373378404352 := rfl
  have hBridge77 : ((q11EdgeS003G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P04AtanValue.hi)) = N3.frac (-834204856272295050906371737911121) (2244391940497994318979732078592000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5610979851244985797449330196480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-408671020742 : Int) * 5610979851244985797449330196480000 ≤ (-2085512153979093354126759177850709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2898776084334040741504477682466816 rfl
  have hInt80 : (-2085512153979093354126759177850709 : Int) * 1099511627776 < ((-408671020742 : Int)+1) * 5610979851244985797449330196480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2712203766910945055944852514013183 rfl
  have hBridge81 : (rdn ((q11EdgeS003G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P04AtanValue.lo))) = N3.frac (-408671020742) 1099511627776 := root129_rdn_cert (-408671020742 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2244391940497994318979732078592000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-408671018135 : Int)-1) * 2244391940497994318979732078592000 < (-834204856272295050906371737911121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 952814289977483585873508621615103 rfl
  have hInt84 : (-834204856272295050906371737911121 : Int) * 1099511627776 ≤ (-408671018135 : Int) * 2244391940497994318979732078592000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1291577650520510733106223456976896 rfl
  have hBridge85 : (rup ((q11EdgeS003G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P04AtanValue.hi))) = N3.frac (-408671018135) 1099511627776 := root129_rup_cert (-408671018135 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G022082P04.g.lo = N3.frac (-204335510371) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-408671020742 : Int) * 549755813888 = (-204335510371 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P04AtanValue.lo))) = q11EdgeS003G022082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G022082P04.g.hi = N3.frac (-408671018135) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-408671018135 : Int) * 1099511627776 = (-408671018135 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G022082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P04AtanValue.hi))) = q11EdgeS003G022082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G022082P04.l.lo = N3.frac (541751253905) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (541751253905 : Int) * 1099511627776 = (541751253905 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P04LogValue.lo) = q11EdgeS003G022082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G022082P04.l.hi = N3.frac (1083502511057) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1083502511057 : Int) * 2199023255552 = (1083502511057 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P04LogValue.hi) = q11EdgeS003G022082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G022082P04.a.lo = N3.frac (1509191847699) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1509191847699 : Int) * 1099511627776 = (1509191847699 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G022082P04AtanValue.lo = q11EdgeS003G022082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G022082P04.a.hi = N3.frac (1509191847701) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1509191847701 : Int) * 1099511627776 = (1509191847701 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G022082P04AtanValue.hi = q11EdgeS003G022082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G022082P04_exact : edge (q11EdgeS003G022082X - pinnedEdge 4) q11EdgeS003G022082Y = q11EdgeS003G022082P04 := by
  rw [q11EdgeS003G022082P04U_exact]
  exact q11EdgeS003G022082P04AtU_exact

end Li2Lean.P0.Q11Data
end
