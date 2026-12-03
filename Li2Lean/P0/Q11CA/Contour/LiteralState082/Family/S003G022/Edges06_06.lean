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
def q11EdgeS003G022082P06U : Rat := ((6913349455279444860729 : Rat) / 5103156446461967605000)
def q11EdgeS003G022082P06LogArgument : Rat := ((50499214295268618563227355535577850206411441 : Rat) / 26042205717066336838811277728069436025000000)
def q11EdgeS003G022082P06AtanArgument : Rat := ((6913349455279444860729 : Rat) / 1644631753450000000000)
theorem q11EdgeS003G022082P06U_exact : q11EdgeS003G022082X - pinnedEdge 6 = q11EdgeS003G022082P06U := by
  have hBridge1 : q11EdgeS003G022082X = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12016505901741412465729 : Int) * 32 - (32 : Int) * 5103156446461967605000) * (5103156446461967605000 : Int) = (6913349455279444860729 : Int) * 5103156446461967605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G022082X - pinnedEdge 6) = N3.frac (6913349455279444860729) (5103156446461967605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G022082P06U = N3.frac (6913349455279444860729) (5103156446461967605000) := rfl
  have hInt9 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6913349455279444860729 : Int) * 5103156446461967605000 = (6913349455279444860729 : Int) * 5103156446461967605000 := rfl
  have hBridge12 : (q11EdgeS003G022082X - pinnedEdge 6) = q11EdgeS003G022082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G022082P06LogArgument_exact : q11EdgeS003G022082P06U ^ 2 + q11EdgeS003G022082Y ^ 2 = q11EdgeS003G022082P06LogArgument := by
  have hBridge1 : q11EdgeS003G022082P06U = N3.frac (6913349455279444860729) (5103156446461967605000) := rfl
  have hInt2 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6913349455279444860729 : Int) * (6913349455279444860729 : Int) * (26042205717066336838811277728069436025000000 : Int) = (47794400690812596976324855535577850206411441 : Int) * 5103156446461967605000 * 5103156446461967605000 := rfl
  have hBridge6 : (q11EdgeS003G022082P06U * q11EdgeS003G022082P06U) = N3.frac (47794400690812596976324855535577850206411441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P06U ^ 2) = (q11EdgeS003G022082P06U * q11EdgeS003G022082P06U) := pow_two q11EdgeS003G022082P06U
  have hBridge8 : (q11EdgeS003G022082P06U ^ 2) = N3.frac (47794400690812596976324855535577850206411441) (26042205717066336838811277728069436025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((47794400690812596976324855535577850206411441 : Int) * 1041688228682653473552451109122777441 + (108192544178240863476100000000000000 : Int) * 26042205717066336838811277728069436025000000) * (26042205717066336838811277728069436025000000 : Int) = (50499214295268618563227355535577850206411441 : Int) * 26042205717066336838811277728069436025000000 * 1041688228682653473552451109122777441 := rfl
  have hBridge21 : ((q11EdgeS003G022082P06U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = N3.frac (50499214295268618563227355535577850206411441) (26042205717066336838811277728069436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G022082P06LogArgument = N3.frac (50499214295268618563227355535577850206411441) (26042205717066336838811277728069436025000000) := rfl
  have hInt23 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50499214295268618563227355535577850206411441 : Int) * 26042205717066336838811277728069436025000000 = (50499214295268618563227355535577850206411441 : Int) * 26042205717066336838811277728069436025000000 := rfl
  have hBridge26 : ((q11EdgeS003G022082P06U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = q11EdgeS003G022082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G022082P06AtanArgument_exact : q11EdgeS003G022082P06U / q11EdgeS003G022082Y = q11EdgeS003G022082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G022082P06U = N3.frac (6913349455279444860729) (5103156446461967605000) := rfl
  have hBridge2 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328926350690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6913349455279444860729 : Int) * 1020631289292393521 * (1644631753450000000000 : Int) = (6913349455279444860729 : Int) * 5103156446461967605000 * (328926350690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G022082P06U / q11EdgeS003G022082Y) = N3.frac (6913349455279444860729) (1644631753450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G022082P06AtanArgument = N3.frac (6913349455279444860729) (1644631753450000000000) := rfl
  have hInt10 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6913349455279444860729 : Int) * 1644631753450000000000 = (6913349455279444860729 : Int) * 1644631753450000000000 := rfl
  have hBridge13 : (q11EdgeS003G022082P06U / q11EdgeS003G022082Y) = q11EdgeS003G022082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G022082P06LogK : Int := 1
def q11EdgeS003G022082P06LogDown : Rat := ((66627988805 : Rat) / 68719476736)
def q11EdgeS003G022082P06LogUp : Rat := ((1066047820881 : Rat) / 1099511627776)
def q11EdgeS003G022082P06LogY : Rat := ((-2091487931 : Rat) / 135347465541)
theorem q11EdgeS003G022082P06LogK_exact : logRed q11EdgeS003G022082P06LogArgument = q11EdgeS003G022082P06LogK := by
  have hBridge1 : q11EdgeS003G022082P06LogArgument = N3.frac (50499214295268618563227355535577850206411441) (26042205717066336838811277728069436025000000) := rfl
  have hInt2 : (26042205717066336838811277728069436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11932292418208057014479671565920469113038161 : Int) * 50499214295268618563227355535577850206411441 + (-23138262496176054883500124252191928813689628 : Int) * 26042205717066336838811277728069436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G022082P06LogArgument.num = (50499214295268618563227355535577850206411441 : Int) ∧ q11EdgeS003G022082P06LogArgument.den = (26042205717066336838811277728069436025000000 : Nat) := N3.canonical hInt2 (11932292418208057014479671565920469113038161) (-23138262496176054883500124252191928813689628) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 50499214295268618563227355535577850206411441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (50499214295268618563227355535577850206411441 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 50499214295268618563227355535577850206411441 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (50499214295268618563227355535577850206411441 : Int) * 1 * (52084411434132673677622555456138872050000000 : Int) = (50499214295268618563227355535577850206411441 : Int) * 26042205717066336838811277728069436025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G022082P06LogArgument / pow2z (1 : Int)) = N3.frac (50499214295268618563227355535577850206411441) (52084411434132673677622555456138872050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (52084411434132673677622555456138872050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52084411434132673677622555456138872049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (50499214295268618563227355535577850206411441 : Int) * 3 ≤ (4 : Int) * 52084411434132673677622555456138872050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56840002850724839020808155217821937580765677 rfl
  have hBridge42 : (q11EdgeS003G022082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (52084411434132673677622555456138872050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52084411434132673677622555456138872049999999 rfl
  have hInt45 : (2 : Int) * 52084411434132673677622555456138872050000000 ≤ (50499214295268618563227355535577850206411441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47328820017540508334436955694455806519234323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G022082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G022082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G022082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 50499214295268618563227355535577850206411441 : Int) - (Nat.log2 26042205717066336838811277728069436025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G022082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G022082P06LogDown_exact : rdn (q11EdgeS003G022082P06LogArgument / pow2z q11EdgeS003G022082P06LogK) = q11EdgeS003G022082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G022082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G022082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P06LogArgument = N3.frac (50499214295268618563227355535577850206411441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52084411434132673677622555456138872050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50499214295268618563227355535577850206411441 : Int) * 1 * (52084411434132673677622555456138872050000000 : Int) = (50499214295268618563227355535577850206411441 : Int) * 26042205717066336838811277728069436025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P06LogArgument / pow2z q11EdgeS003G022082P06LogK) = N3.frac (50499214295268618563227355535577850206411441) (52084411434132673677622555456138872050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52084411434132673677622555456138872050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1066047820880 : Int) * 52084411434132673677622555456138872050000000 ≤ (50499214295268618563227355535577850206411441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25355064787299197741287393658502681499785216 rfl
  have hInt18 : (50499214295268618563227355535577850206411441 : Int) * 1099511627776 < ((1066047820880 : Int)+1) * 52084411434132673677622555456138872050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26729346646833475936335161797636190550214783 rfl
  have hBridge19 : (rdn (q11EdgeS003G022082P06LogArgument / pow2z q11EdgeS003G022082P06LogK)) = N3.frac (1066047820880) 1099511627776 := root129_rdn_cert (1066047820880 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082P06LogDown = N3.frac (66627988805) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1066047820880 : Int) * 68719476736 = (66627988805 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G022082P06LogArgument / pow2z q11EdgeS003G022082P06LogK)) = q11EdgeS003G022082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082P06LogUp_exact : rup (q11EdgeS003G022082P06LogArgument / pow2z q11EdgeS003G022082P06LogK) = q11EdgeS003G022082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G022082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G022082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P06LogArgument = N3.frac (50499214295268618563227355535577850206411441) (26042205717066336838811277728069436025000000) := rfl
  have hInt10 : (26042205717066336838811277728069436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52084411434132673677622555456138872050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50499214295268618563227355535577850206411441 : Int) * 1 * (52084411434132673677622555456138872050000000 : Int) = (50499214295268618563227355535577850206411441 : Int) * 26042205717066336838811277728069436025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P06LogArgument / pow2z q11EdgeS003G022082P06LogK) = N3.frac (50499214295268618563227355535577850206411441) (52084411434132673677622555456138872050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52084411434132673677622555456138872050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1066047820881 : Int)-1) * 52084411434132673677622555456138872050000000 < (50499214295268618563227355535577850206411441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25355064787299197741287393658502681499785215 rfl
  have hInt18 : (50499214295268618563227355535577850206411441 : Int) * 1099511627776 ≤ (1066047820881 : Int) * 52084411434132673677622555456138872050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26729346646833475936335161797636190550214784 rfl
  have hBridge19 : (rup (q11EdgeS003G022082P06LogArgument / pow2z q11EdgeS003G022082P06LogK)) = N3.frac (1066047820881) 1099511627776 := root129_rup_cert (1066047820881 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082P06LogUp = N3.frac (1066047820881) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1066047820881 : Int) * 1099511627776 = (1066047820881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G022082P06LogArgument / pow2z q11EdgeS003G022082P06LogK)) = q11EdgeS003G022082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082P06LogY_exact : logCoordinate q11EdgeS003G022082P06LogDown = q11EdgeS003G022082P06LogY := by
  have hBridge1 : q11EdgeS003G022082P06LogDown = N3.frac (66627988805) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((66627988805 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-2091487931 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS003G022082P06LogDown - (1 : Rat)) = N3.frac (-2091487931) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((66627988805 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (135347465541 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS003G022082P06LogDown + (1 : Rat)) = N3.frac (135347465541) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-2091487931 : Int) * 68719476736 * (135347465541 : Int) = (-2091487931 : Int) * 68719476736 * (135347465541 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G022082P06LogDown - (1 : Rat)) / (q11EdgeS003G022082P06LogDown + (1 : Rat))) = N3.frac (-2091487931) (135347465541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G022082P06LogDown = ((q11EdgeS003G022082P06LogDown - (1 : Rat)) / (q11EdgeS003G022082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G022082P06LogDown = N3.frac (-2091487931) (135347465541) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G022082P06LogY = N3.frac (-2091487931) (135347465541) := rfl
  have hInt23 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-2091487931 : Int) * 135347465541 = (-2091487931 : Int) * 135347465541 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G022082P06LogDown = q11EdgeS003G022082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G022082P06LogH0 : Rat := ((264773992399483061035171118815914855757310982072144121878533133708591265791065761313628202889374138524524398831844 : Rat) / 264752916205054427528430213620331983480534551984219587144768390398974742552123684321273184836606584184666331699795)
def q11EdgeS003G022082P06LogH1 : Rat := ((4818162805207932561342833571222103167457249042968115204746705524003363260305224528874753209 : Rat) / 14452417433744013852764391816264285761146470216390883681467209958392667885137300394537717195)
def q11EdgeS003G022082P06LogH2 : Rat := ((157813560653653786845183164867676178431358134628183727418539282595104 : Rat) / 788933216196998026780132016368274702414809438550338070075134590062595)
def q11EdgeS003G022082P06LogH3 : Rat := ((1230701155381966153451980685152442735343890797 : Rat) / 8613308084579695200949451575669009929276179199)
def q11EdgeS003G022082P06LogH4 : Rat := ((7464728503999395355420 : Rat) / 67169433570698002216497)
def q11EdgeS003G022082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082P06LogP1 : Rat := ((4374321765518660761 : Rat) / 18318936428372182422681)
def q11EdgeS003G022082P06LogP2 : Rat := ((19134690908290293336256535315001099121 : Rat) / 335583431866741371465563048402688698543227761)
def q11EdgeS003G022082P06LogP3 : Rat := ((83701294916606262427015050802596482381614513350934291081 : Rat) / 6147531554781802806078950776895647031803709910781855091494555247241)
def q11EdgeS003G022082P06LogP4 : Rat := ((366136396155807210987926096316139844602063753918846228463703917438066972641 : Rat) / 112616239743459848203358897269591837099842625062786106608835402273189619884186756321073121)
def q11EdgeS003G022082P06LogP5 : Rat := ((1601598406852910396028400717947462153953613631068541229635008075662063932648294817763947239801 : Rat) / 2063009736662761772948806859379210260887282223253659120608584860251751240665898838867063777947583772867529857401)
def q11EdgeS003G022082P06LogP6 : Rat := ((7005906770716697347456520939728111520536649985572080512182261668641702086168961769619560378906993762524036148561 : Rat) / 37792144217037969755363401459950530100351523284059807503323381491901330141844203813008738608793304093538143073536864000435606638112081)
theorem q11EdgeS003G022082P06LogH6_exact : hsum (q11EdgeS003G022082P06LogY ^ 2) 6 0 = q11EdgeS003G022082P06LogH6 := by
  have hBridge1 : q11EdgeS003G022082P06LogY = N3.frac (-2091487931) (135347465541) := rfl
  have hInt2 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2091487931 : Int) * (-2091487931 : Int) * (18318936428372182422681 : Int) = (4374321765518660761 : Int) * 135347465541 * 135347465541 := rfl
  have hBridge6 : (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) = N3.frac (4374321765518660761) (18318936428372182422681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P06LogY ^ 2) = (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) := pow_two q11EdgeS003G022082P06LogY
  have hBridge8 : (q11EdgeS003G022082P06LogY ^ 2) = N3.frac (4374321765518660761) (18318936428372182422681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G022082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G022082P06LogH5_exact : hsum (q11EdgeS003G022082P06LogY ^ 2) 5 1 = q11EdgeS003G022082P06LogH5 := by
  have hBridge1 : q11EdgeS003G022082P06LogY = N3.frac (-2091487931) (135347465541) := rfl
  have hInt2 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2091487931 : Int) * (-2091487931 : Int) * (18318936428372182422681 : Int) = (4374321765518660761 : Int) * 135347465541 * 135347465541 := rfl
  have hBridge6 : (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) = N3.frac (4374321765518660761) (18318936428372182422681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P06LogY ^ 2) = (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) := pow_two q11EdgeS003G022082P06LogY
  have hBridge8 : (q11EdgeS003G022082P06LogY ^ 2) = N3.frac (4374321765518660761) (18318936428372182422681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4374321765518660761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 18318936428372182422681 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G022082P06LogY ^ 2) * q11EdgeS003G022082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082P06LogY ^ 2) * q11EdgeS003G022082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082P06LogY ^ 2) * q11EdgeS003G022082P06LogH6)) = q11EdgeS003G022082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P06LogY ^ 2) 5 0 q11EdgeS003G022082P06LogH6 q11EdgeS003G022082P06LogH5 q11EdgeS003G022082P06LogH6_exact hBridge32
theorem q11EdgeS003G022082P06LogH4_exact : hsum (q11EdgeS003G022082P06LogY ^ 2) 4 2 = q11EdgeS003G022082P06LogH4 := by
  have hBridge1 : q11EdgeS003G022082P06LogY = N3.frac (-2091487931) (135347465541) := rfl
  have hInt2 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2091487931 : Int) * (-2091487931 : Int) * (18318936428372182422681 : Int) = (4374321765518660761 : Int) * 135347465541 * 135347465541 := rfl
  have hBridge6 : (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) = N3.frac (4374321765518660761) (18318936428372182422681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P06LogY ^ 2) = (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) := pow_two q11EdgeS003G022082P06LogY
  have hBridge8 : (q11EdgeS003G022082P06LogY ^ 2) = N3.frac (4374321765518660761) (18318936428372182422681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P06LogH4 = N3.frac (7464728503999395355420) (67169433570698002216497) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (201508300712094006649491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4374321765518660761 : Int) * (1 : Int) * (201508300712094006649491 : Int) = (4374321765518660761 : Int) * 18318936428372182422681 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G022082P06LogY ^ 2) * q11EdgeS003G022082P06LogH5) = N3.frac (4374321765518660761) (201508300712094006649491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (201508300712094006649491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67169433570698002216497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 201508300712094006649491 + (4374321765518660761 : Int) * 9) * (67169433570698002216497 : Int) = (7464728503999395355420 : Int) * 9 * 201508300712094006649491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082P06LogY ^ 2) * q11EdgeS003G022082P06LogH5)) = N3.frac (7464728503999395355420) (67169433570698002216497) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67169433570698002216497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67169433570698002216497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7464728503999395355420 : Int) * 67169433570698002216497 = (7464728503999395355420 : Int) * 67169433570698002216497 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082P06LogY ^ 2) * q11EdgeS003G022082P06LogH5)) = q11EdgeS003G022082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P06LogY ^ 2) 4 1 q11EdgeS003G022082P06LogH5 q11EdgeS003G022082P06LogH4 q11EdgeS003G022082P06LogH5_exact hBridge32
theorem q11EdgeS003G022082P06LogH3_exact : hsum (q11EdgeS003G022082P06LogY ^ 2) 3 3 = q11EdgeS003G022082P06LogH3 := by
  have hBridge1 : q11EdgeS003G022082P06LogY = N3.frac (-2091487931) (135347465541) := rfl
  have hInt2 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2091487931 : Int) * (-2091487931 : Int) * (18318936428372182422681 : Int) = (4374321765518660761 : Int) * 135347465541 * 135347465541 := rfl
  have hBridge6 : (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) = N3.frac (4374321765518660761) (18318936428372182422681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P06LogY ^ 2) = (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) := pow_two q11EdgeS003G022082P06LogY
  have hBridge8 : (q11EdgeS003G022082P06LogY ^ 2) = N3.frac (4374321765518660761) (18318936428372182422681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P06LogH3 = N3.frac (1230701155381966153451980685152442735343890797) (8613308084579695200949451575669009929276179199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P06LogH4 = N3.frac (7464728503999395355420) (67169433570698002216497) := rfl
  have hInt19 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67169433570698002216497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1230472583511385028707064510809858561325168457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4374321765518660761 : Int) * (7464728503999395355420 : Int) * (1230472583511385028707064510809858561325168457 : Int) = (32653124368732106416596334654882002674620 : Int) * 18318936428372182422681 * 67169433570698002216497 := rfl
  have hBridge23 : ((q11EdgeS003G022082P06LogY ^ 2) * q11EdgeS003G022082P06LogH4) = N3.frac (32653124368732106416596334654882002674620) (1230472583511385028707064510809858561325168457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1230472583511385028707064510809858561325168457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8613308084579695200949451575669009929276179199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1230472583511385028707064510809858561325168457 + (32653124368732106416596334654882002674620 : Int) * 7) * (8613308084579695200949451575669009929276179199 : Int) = (1230701155381966153451980685152442735343890797 : Int) * 7 * 1230472583511385028707064510809858561325168457 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082P06LogY ^ 2) * q11EdgeS003G022082P06LogH4)) = N3.frac (1230701155381966153451980685152442735343890797) (8613308084579695200949451575669009929276179199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8613308084579695200949451575669009929276179199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8613308084579695200949451575669009929276179199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1230701155381966153451980685152442735343890797 : Int) * 8613308084579695200949451575669009929276179199 = (1230701155381966153451980685152442735343890797 : Int) * 8613308084579695200949451575669009929276179199 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082P06LogY ^ 2) * q11EdgeS003G022082P06LogH4)) = q11EdgeS003G022082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P06LogY ^ 2) 3 2 q11EdgeS003G022082P06LogH4 q11EdgeS003G022082P06LogH3 q11EdgeS003G022082P06LogH4_exact hBridge32
theorem q11EdgeS003G022082P06LogH2_exact : hsum (q11EdgeS003G022082P06LogY ^ 2) 2 4 = q11EdgeS003G022082P06LogH2 := by
  have hBridge1 : q11EdgeS003G022082P06LogY = N3.frac (-2091487931) (135347465541) := rfl
  have hInt2 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2091487931 : Int) * (-2091487931 : Int) * (18318936428372182422681 : Int) = (4374321765518660761 : Int) * 135347465541 * 135347465541 := rfl
  have hBridge6 : (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) = N3.frac (4374321765518660761) (18318936428372182422681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P06LogY ^ 2) = (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) := pow_two q11EdgeS003G022082P06LogY
  have hBridge8 : (q11EdgeS003G022082P06LogY ^ 2) = N3.frac (4374321765518660761) (18318936428372182422681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P06LogH2 = N3.frac (157813560653653786845183164867676178431358134628183727418539282595104) (788933216196998026780132016368274702414809438550338070075134590062595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P06LogH3 = N3.frac (1230701155381966153451980685152442735343890797) (8613308084579695200949451575669009929276179199) := rfl
  have hInt19 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8613308084579695200949451575669009929276179199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157786643239399605356026403273654940482961887710067614015026918012519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4374321765518660761 : Int) * (1230701155381966153451980685152442735343890797 : Int) * (157786643239399605356026403273654940482961887710067614015026918012519 : Int) = (5383482850836297831352318804247589679249383623222680702472916517 : Int) * 18318936428372182422681 * 8613308084579695200949451575669009929276179199 := rfl
  have hBridge23 : ((q11EdgeS003G022082P06LogY ^ 2) * q11EdgeS003G022082P06LogH3) = N3.frac (5383482850836297831352318804247589679249383623222680702472916517) (157786643239399605356026403273654940482961887710067614015026918012519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157786643239399605356026403273654940482961887710067614015026918012519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (788933216196998026780132016368274702414809438550338070075134590062595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 157786643239399605356026403273654940482961887710067614015026918012519 + (5383482850836297831352318804247589679249383623222680702472916517 : Int) * 5) * (788933216196998026780132016368274702414809438550338070075134590062595 : Int) = (157813560653653786845183164867676178431358134628183727418539282595104 : Int) * 5 * 157786643239399605356026403273654940482961887710067614015026918012519 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082P06LogY ^ 2) * q11EdgeS003G022082P06LogH3)) = N3.frac (157813560653653786845183164867676178431358134628183727418539282595104) (788933216196998026780132016368274702414809438550338070075134590062595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (788933216196998026780132016368274702414809438550338070075134590062595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (788933216196998026780132016368274702414809438550338070075134590062595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (157813560653653786845183164867676178431358134628183727418539282595104 : Int) * 788933216196998026780132016368274702414809438550338070075134590062595 = (157813560653653786845183164867676178431358134628183727418539282595104 : Int) * 788933216196998026780132016368274702414809438550338070075134590062595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082P06LogY ^ 2) * q11EdgeS003G022082P06LogH3)) = q11EdgeS003G022082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P06LogY ^ 2) 2 3 q11EdgeS003G022082P06LogH3 q11EdgeS003G022082P06LogH2 q11EdgeS003G022082P06LogH3_exact hBridge32
theorem q11EdgeS003G022082P06LogH1_exact : hsum (q11EdgeS003G022082P06LogY ^ 2) 1 5 = q11EdgeS003G022082P06LogH1 := by
  have hBridge1 : q11EdgeS003G022082P06LogY = N3.frac (-2091487931) (135347465541) := rfl
  have hInt2 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2091487931 : Int) * (-2091487931 : Int) * (18318936428372182422681 : Int) = (4374321765518660761 : Int) * 135347465541 * 135347465541 := rfl
  have hBridge6 : (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) = N3.frac (4374321765518660761) (18318936428372182422681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P06LogY ^ 2) = (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) := pow_two q11EdgeS003G022082P06LogY
  have hBridge8 : (q11EdgeS003G022082P06LogY ^ 2) = N3.frac (4374321765518660761) (18318936428372182422681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P06LogH1 = N3.frac (4818162805207932561342833571222103167457249042968115204746705524003363260305224528874753209) (14452417433744013852764391816264285761146470216390883681467209958392667885137300394537717195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P06LogH2 = N3.frac (157813560653653786845183164867676178431358134628183727418539282595104) (788933216196998026780132016368274702414809438550338070075134590062595) := rfl
  have hInt19 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (788933216196998026780132016368274702414809438550338070075134590062595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14452417433744013852764391816264285761146470216390883681467209958392667885137300394537717195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4374321765518660761 : Int) * (157813560653653786845183164867676178431358134628183727418539282595104 : Int) * (14452417433744013852764391816264285761146470216390883681467209958392667885137300394537717195 : Int) = (690327293261277088036299134007913741758970837820644257635537872473965259457730695514144 : Int) * 18318936428372182422681 * 788933216196998026780132016368274702414809438550338070075134590062595 := rfl
  have hBridge23 : ((q11EdgeS003G022082P06LogY ^ 2) * q11EdgeS003G022082P06LogH2) = N3.frac (690327293261277088036299134007913741758970837820644257635537872473965259457730695514144) (14452417433744013852764391816264285761146470216390883681467209958392667885137300394537717195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14452417433744013852764391816264285761146470216390883681467209958392667885137300394537717195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14452417433744013852764391816264285761146470216390883681467209958392667885137300394537717195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14452417433744013852764391816264285761146470216390883681467209958392667885137300394537717195 + (690327293261277088036299134007913741758970837820644257635537872473965259457730695514144 : Int) * 3) * (14452417433744013852764391816264285761146470216390883681467209958392667885137300394537717195 : Int) = (4818162805207932561342833571222103167457249042968115204746705524003363260305224528874753209 : Int) * 3 * 14452417433744013852764391816264285761146470216390883681467209958392667885137300394537717195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082P06LogY ^ 2) * q11EdgeS003G022082P06LogH2)) = N3.frac (4818162805207932561342833571222103167457249042968115204746705524003363260305224528874753209) (14452417433744013852764391816264285761146470216390883681467209958392667885137300394537717195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14452417433744013852764391816264285761146470216390883681467209958392667885137300394537717195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14452417433744013852764391816264285761146470216390883681467209958392667885137300394537717195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4818162805207932561342833571222103167457249042968115204746705524003363260305224528874753209 : Int) * 14452417433744013852764391816264285761146470216390883681467209958392667885137300394537717195 = (4818162805207932561342833571222103167457249042968115204746705524003363260305224528874753209 : Int) * 14452417433744013852764391816264285761146470216390883681467209958392667885137300394537717195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082P06LogY ^ 2) * q11EdgeS003G022082P06LogH2)) = q11EdgeS003G022082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P06LogY ^ 2) 1 4 q11EdgeS003G022082P06LogH2 q11EdgeS003G022082P06LogH1 q11EdgeS003G022082P06LogH2_exact hBridge32
theorem q11EdgeS003G022082P06LogH0_exact : hsum (q11EdgeS003G022082P06LogY ^ 2) 0 6 = q11EdgeS003G022082P06LogH0 := by
  have hBridge1 : q11EdgeS003G022082P06LogY = N3.frac (-2091487931) (135347465541) := rfl
  have hInt2 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-2091487931 : Int) * (-2091487931 : Int) * (18318936428372182422681 : Int) = (4374321765518660761 : Int) * 135347465541 * 135347465541 := rfl
  have hBridge6 : (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) = N3.frac (4374321765518660761) (18318936428372182422681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P06LogY ^ 2) = (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) := pow_two q11EdgeS003G022082P06LogY
  have hBridge8 : (q11EdgeS003G022082P06LogY ^ 2) = N3.frac (4374321765518660761) (18318936428372182422681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P06LogH0 = N3.frac (264773992399483061035171118815914855757310982072144121878533133708591265791065761313628202889374138524524398831844) (264752916205054427528430213620331983480534551984219587144768390398974742552123684321273184836606584184666331699795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P06LogH1 = N3.frac (4818162805207932561342833571222103167457249042968115204746705524003363260305224528874753209) (14452417433744013852764391816264285761146470216390883681467209958392667885137300394537717195) := rfl
  have hInt19 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14452417433744013852764391816264285761146470216390883681467209958392667885137300394537717195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (264752916205054427528430213620331983480534551984219587144768390398974742552123684321273184836606584184666331699795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4374321765518660761 : Int) * (4818162805207932561342833571222103167457249042968115204746705524003363260305224528874753209 : Int) * (264752916205054427528430213620331983480534551984219587144768390398974742552123684321273184836606584184666331699795 : Int) = (21076194428633506740905195582872276776430087924534733764743309616523238942076992355018052767554339858067132049 : Int) * 18318936428372182422681 * 14452417433744013852764391816264285761146470216390883681467209958392667885137300394537717195 := rfl
  have hBridge23 : ((q11EdgeS003G022082P06LogY ^ 2) * q11EdgeS003G022082P06LogH1) = N3.frac (21076194428633506740905195582872276776430087924534733764743309616523238942076992355018052767554339858067132049) (264752916205054427528430213620331983480534551984219587144768390398974742552123684321273184836606584184666331699795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (264752916205054427528430213620331983480534551984219587144768390398974742552123684321273184836606584184666331699795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (264752916205054427528430213620331983480534551984219587144768390398974742552123684321273184836606584184666331699795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 264752916205054427528430213620331983480534551984219587144768390398974742552123684321273184836606584184666331699795 + (21076194428633506740905195582872276776430087924534733764743309616523238942076992355018052767554339858067132049 : Int) * 1) * (264752916205054427528430213620331983480534551984219587144768390398974742552123684321273184836606584184666331699795 : Int) = (264773992399483061035171118815914855757310982072144121878533133708591265791065761313628202889374138524524398831844 : Int) * 1 * 264752916205054427528430213620331983480534551984219587144768390398974742552123684321273184836606584184666331699795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082P06LogY ^ 2) * q11EdgeS003G022082P06LogH1)) = N3.frac (264773992399483061035171118815914855757310982072144121878533133708591265791065761313628202889374138524524398831844) (264752916205054427528430213620331983480534551984219587144768390398974742552123684321273184836606584184666331699795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (264752916205054427528430213620331983480534551984219587144768390398974742552123684321273184836606584184666331699795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (264752916205054427528430213620331983480534551984219587144768390398974742552123684321273184836606584184666331699795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (264773992399483061035171118815914855757310982072144121878533133708591265791065761313628202889374138524524398831844 : Int) * 264752916205054427528430213620331983480534551984219587144768390398974742552123684321273184836606584184666331699795 = (264773992399483061035171118815914855757310982072144121878533133708591265791065761313628202889374138524524398831844 : Int) * 264752916205054427528430213620331983480534551984219587144768390398974742552123684321273184836606584184666331699795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082P06LogY ^ 2) * q11EdgeS003G022082P06LogH1)) = q11EdgeS003G022082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P06LogY ^ 2) 0 5 q11EdgeS003G022082P06LogH1 q11EdgeS003G022082P06LogH0 q11EdgeS003G022082P06LogH1_exact hBridge32
theorem q11EdgeS003G022082P06LogP0_exact : (q11EdgeS003G022082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G022082P06LogP0 := by
  have hBridge1 : q11EdgeS003G022082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G022082P06LogP1_exact : (q11EdgeS003G022082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G022082P06LogP1 := by
  have hBridge1 : q11EdgeS003G022082P06LogP1 = N3.frac (4374321765518660761) (18318936428372182422681) := rfl
  have hBridge2 : q11EdgeS003G022082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082P06LogY = N3.frac (-2091487931) (135347465541) := rfl
  have hInt4 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2091487931 : Int) * (-2091487931 : Int) * (18318936428372182422681 : Int) = (4374321765518660761 : Int) * 135347465541 * 135347465541 := rfl
  have hBridge8 : (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) = N3.frac (4374321765518660761) (18318936428372182422681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P06LogY ^ 2) = (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) := pow_two q11EdgeS003G022082P06LogY
  have hBridge10 : (q11EdgeS003G022082P06LogY ^ 2) = N3.frac (4374321765518660761) (18318936428372182422681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4374321765518660761 : Int) * (18318936428372182422681 : Int) = (4374321765518660761 : Int) * 1 * 18318936428372182422681 := rfl
  have hBridge15 : (q11EdgeS003G022082P06LogP0 * (q11EdgeS003G022082P06LogY ^ 2)) = N3.frac (4374321765518660761) (18318936428372182422681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4374321765518660761 : Int) * 18318936428372182422681 = (4374321765518660761 : Int) * 18318936428372182422681 := rfl
  have hBridge19 : (q11EdgeS003G022082P06LogP0 * (q11EdgeS003G022082P06LogY ^ 2)) = q11EdgeS003G022082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P06LogY ^ 2) 0 q11EdgeS003G022082P06LogP0 q11EdgeS003G022082P06LogP1 q11EdgeS003G022082P06LogP0_exact hBridge19
theorem q11EdgeS003G022082P06LogP2_exact : (q11EdgeS003G022082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G022082P06LogP2 := by
  have hBridge1 : q11EdgeS003G022082P06LogP2 = N3.frac (19134690908290293336256535315001099121) (335583431866741371465563048402688698543227761) := rfl
  have hBridge2 : q11EdgeS003G022082P06LogP1 = N3.frac (4374321765518660761) (18318936428372182422681) := rfl
  have hBridge3 : q11EdgeS003G022082P06LogY = N3.frac (-2091487931) (135347465541) := rfl
  have hInt4 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2091487931 : Int) * (-2091487931 : Int) * (18318936428372182422681 : Int) = (4374321765518660761 : Int) * 135347465541 * 135347465541 := rfl
  have hBridge8 : (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) = N3.frac (4374321765518660761) (18318936428372182422681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P06LogY ^ 2) = (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) := pow_two q11EdgeS003G022082P06LogY
  have hBridge10 : (q11EdgeS003G022082P06LogY ^ 2) = N3.frac (4374321765518660761) (18318936428372182422681) := hBridge9.trans hBridge8
  have hInt11 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (335583431866741371465563048402688698543227761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4374321765518660761 : Int) * (4374321765518660761 : Int) * (335583431866741371465563048402688698543227761 : Int) = (19134690908290293336256535315001099121 : Int) * 18318936428372182422681 * 18318936428372182422681 := rfl
  have hBridge15 : (q11EdgeS003G022082P06LogP1 * (q11EdgeS003G022082P06LogY ^ 2)) = N3.frac (19134690908290293336256535315001099121) (335583431866741371465563048402688698543227761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (335583431866741371465563048402688698543227761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (335583431866741371465563048402688698543227761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19134690908290293336256535315001099121 : Int) * 335583431866741371465563048402688698543227761 = (19134690908290293336256535315001099121 : Int) * 335583431866741371465563048402688698543227761 := rfl
  have hBridge19 : (q11EdgeS003G022082P06LogP1 * (q11EdgeS003G022082P06LogY ^ 2)) = q11EdgeS003G022082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P06LogY ^ 2) 1 q11EdgeS003G022082P06LogP1 q11EdgeS003G022082P06LogP2 q11EdgeS003G022082P06LogP1_exact hBridge19
theorem q11EdgeS003G022082P06LogP3_exact : (q11EdgeS003G022082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G022082P06LogP3 := by
  have hBridge1 : q11EdgeS003G022082P06LogP3 = N3.frac (83701294916606262427015050802596482381614513350934291081) (6147531554781802806078950776895647031803709910781855091494555247241) := rfl
  have hBridge2 : q11EdgeS003G022082P06LogP2 = N3.frac (19134690908290293336256535315001099121) (335583431866741371465563048402688698543227761) := rfl
  have hBridge3 : q11EdgeS003G022082P06LogY = N3.frac (-2091487931) (135347465541) := rfl
  have hInt4 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2091487931 : Int) * (-2091487931 : Int) * (18318936428372182422681 : Int) = (4374321765518660761 : Int) * 135347465541 * 135347465541 := rfl
  have hBridge8 : (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) = N3.frac (4374321765518660761) (18318936428372182422681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P06LogY ^ 2) = (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) := pow_two q11EdgeS003G022082P06LogY
  have hBridge10 : (q11EdgeS003G022082P06LogY ^ 2) = N3.frac (4374321765518660761) (18318936428372182422681) := hBridge9.trans hBridge8
  have hInt11 : (335583431866741371465563048402688698543227761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6147531554781802806078950776895647031803709910781855091494555247241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19134690908290293336256535315001099121 : Int) * (4374321765518660761 : Int) * (6147531554781802806078950776895647031803709910781855091494555247241 : Int) = (83701294916606262427015050802596482381614513350934291081 : Int) * 335583431866741371465563048402688698543227761 * 18318936428372182422681 := rfl
  have hBridge15 : (q11EdgeS003G022082P06LogP2 * (q11EdgeS003G022082P06LogY ^ 2)) = N3.frac (83701294916606262427015050802596482381614513350934291081) (6147531554781802806078950776895647031803709910781855091494555247241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6147531554781802806078950776895647031803709910781855091494555247241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6147531554781802806078950776895647031803709910781855091494555247241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83701294916606262427015050802596482381614513350934291081 : Int) * 6147531554781802806078950776895647031803709910781855091494555247241 = (83701294916606262427015050802596482381614513350934291081 : Int) * 6147531554781802806078950776895647031803709910781855091494555247241 := rfl
  have hBridge19 : (q11EdgeS003G022082P06LogP2 * (q11EdgeS003G022082P06LogY ^ 2)) = q11EdgeS003G022082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P06LogY ^ 2) 2 q11EdgeS003G022082P06LogP2 q11EdgeS003G022082P06LogP3 q11EdgeS003G022082P06LogP2_exact hBridge19
theorem q11EdgeS003G022082P06LogP4_exact : (q11EdgeS003G022082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G022082P06LogP4 := by
  have hBridge1 : q11EdgeS003G022082P06LogP4 = N3.frac (366136396155807210987926096316139844602063753918846228463703917438066972641) (112616239743459848203358897269591837099842625062786106608835402273189619884186756321073121) := rfl
  have hBridge2 : q11EdgeS003G022082P06LogP3 = N3.frac (83701294916606262427015050802596482381614513350934291081) (6147531554781802806078950776895647031803709910781855091494555247241) := rfl
  have hBridge3 : q11EdgeS003G022082P06LogY = N3.frac (-2091487931) (135347465541) := rfl
  have hInt4 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2091487931 : Int) * (-2091487931 : Int) * (18318936428372182422681 : Int) = (4374321765518660761 : Int) * 135347465541 * 135347465541 := rfl
  have hBridge8 : (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) = N3.frac (4374321765518660761) (18318936428372182422681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P06LogY ^ 2) = (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) := pow_two q11EdgeS003G022082P06LogY
  have hBridge10 : (q11EdgeS003G022082P06LogY ^ 2) = N3.frac (4374321765518660761) (18318936428372182422681) := hBridge9.trans hBridge8
  have hInt11 : (6147531554781802806078950776895647031803709910781855091494555247241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (112616239743459848203358897269591837099842625062786106608835402273189619884186756321073121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83701294916606262427015050802596482381614513350934291081 : Int) * (4374321765518660761 : Int) * (112616239743459848203358897269591837099842625062786106608835402273189619884186756321073121 : Int) = (366136396155807210987926096316139844602063753918846228463703917438066972641 : Int) * 6147531554781802806078950776895647031803709910781855091494555247241 * 18318936428372182422681 := rfl
  have hBridge15 : (q11EdgeS003G022082P06LogP3 * (q11EdgeS003G022082P06LogY ^ 2)) = N3.frac (366136396155807210987926096316139844602063753918846228463703917438066972641) (112616239743459848203358897269591837099842625062786106608835402273189619884186756321073121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (112616239743459848203358897269591837099842625062786106608835402273189619884186756321073121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (112616239743459848203358897269591837099842625062786106608835402273189619884186756321073121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (366136396155807210987926096316139844602063753918846228463703917438066972641 : Int) * 112616239743459848203358897269591837099842625062786106608835402273189619884186756321073121 = (366136396155807210987926096316139844602063753918846228463703917438066972641 : Int) * 112616239743459848203358897269591837099842625062786106608835402273189619884186756321073121 := rfl
  have hBridge19 : (q11EdgeS003G022082P06LogP3 * (q11EdgeS003G022082P06LogY ^ 2)) = q11EdgeS003G022082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P06LogY ^ 2) 3 q11EdgeS003G022082P06LogP3 q11EdgeS003G022082P06LogP4 q11EdgeS003G022082P06LogP3_exact hBridge19
theorem q11EdgeS003G022082P06LogP5_exact : (q11EdgeS003G022082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G022082P06LogP5 := by
  have hBridge1 : q11EdgeS003G022082P06LogP5 = N3.frac (1601598406852910396028400717947462153953613631068541229635008075662063932648294817763947239801) (2063009736662761772948806859379210260887282223253659120608584860251751240665898838867063777947583772867529857401) := rfl
  have hBridge2 : q11EdgeS003G022082P06LogP4 = N3.frac (366136396155807210987926096316139844602063753918846228463703917438066972641) (112616239743459848203358897269591837099842625062786106608835402273189619884186756321073121) := rfl
  have hBridge3 : q11EdgeS003G022082P06LogY = N3.frac (-2091487931) (135347465541) := rfl
  have hInt4 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2091487931 : Int) * (-2091487931 : Int) * (18318936428372182422681 : Int) = (4374321765518660761 : Int) * 135347465541 * 135347465541 := rfl
  have hBridge8 : (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) = N3.frac (4374321765518660761) (18318936428372182422681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P06LogY ^ 2) = (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) := pow_two q11EdgeS003G022082P06LogY
  have hBridge10 : (q11EdgeS003G022082P06LogY ^ 2) = N3.frac (4374321765518660761) (18318936428372182422681) := hBridge9.trans hBridge8
  have hInt11 : (112616239743459848203358897269591837099842625062786106608835402273189619884186756321073121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2063009736662761772948806859379210260887282223253659120608584860251751240665898838867063777947583772867529857401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (366136396155807210987926096316139844602063753918846228463703917438066972641 : Int) * (4374321765518660761 : Int) * (2063009736662761772948806859379210260887282223253659120608584860251751240665898838867063777947583772867529857401 : Int) = (1601598406852910396028400717947462153953613631068541229635008075662063932648294817763947239801 : Int) * 112616239743459848203358897269591837099842625062786106608835402273189619884186756321073121 * 18318936428372182422681 := rfl
  have hBridge15 : (q11EdgeS003G022082P06LogP4 * (q11EdgeS003G022082P06LogY ^ 2)) = N3.frac (1601598406852910396028400717947462153953613631068541229635008075662063932648294817763947239801) (2063009736662761772948806859379210260887282223253659120608584860251751240665898838867063777947583772867529857401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2063009736662761772948806859379210260887282223253659120608584860251751240665898838867063777947583772867529857401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2063009736662761772948806859379210260887282223253659120608584860251751240665898838867063777947583772867529857401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1601598406852910396028400717947462153953613631068541229635008075662063932648294817763947239801 : Int) * 2063009736662761772948806859379210260887282223253659120608584860251751240665898838867063777947583772867529857401 = (1601598406852910396028400717947462153953613631068541229635008075662063932648294817763947239801 : Int) * 2063009736662761772948806859379210260887282223253659120608584860251751240665898838867063777947583772867529857401 := rfl
  have hBridge19 : (q11EdgeS003G022082P06LogP4 * (q11EdgeS003G022082P06LogY ^ 2)) = q11EdgeS003G022082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P06LogY ^ 2) 4 q11EdgeS003G022082P06LogP4 q11EdgeS003G022082P06LogP5 q11EdgeS003G022082P06LogP4_exact hBridge19
theorem q11EdgeS003G022082P06LogP6_exact : (q11EdgeS003G022082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G022082P06LogP6 := by
  have hBridge1 : q11EdgeS003G022082P06LogP6 = N3.frac (7005906770716697347456520939728111520536649985572080512182261668641702086168961769619560378906993762524036148561) (37792144217037969755363401459950530100351523284059807503323381491901330141844203813008738608793304093538143073536864000435606638112081) := rfl
  have hBridge2 : q11EdgeS003G022082P06LogP5 = N3.frac (1601598406852910396028400717947462153953613631068541229635008075662063932648294817763947239801) (2063009736662761772948806859379210260887282223253659120608584860251751240665898838867063777947583772867529857401) := rfl
  have hBridge3 : q11EdgeS003G022082P06LogY = N3.frac (-2091487931) (135347465541) := rfl
  have hInt4 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-2091487931 : Int) * (-2091487931 : Int) * (18318936428372182422681 : Int) = (4374321765518660761 : Int) * 135347465541 * 135347465541 := rfl
  have hBridge8 : (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) = N3.frac (4374321765518660761) (18318936428372182422681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P06LogY ^ 2) = (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) := pow_two q11EdgeS003G022082P06LogY
  have hBridge10 : (q11EdgeS003G022082P06LogY ^ 2) = N3.frac (4374321765518660761) (18318936428372182422681) := hBridge9.trans hBridge8
  have hInt11 : (2063009736662761772948806859379210260887282223253659120608584860251751240665898838867063777947583772867529857401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37792144217037969755363401459950530100351523284059807503323381491901330141844203813008738608793304093538143073536864000435606638112081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1601598406852910396028400717947462153953613631068541229635008075662063932648294817763947239801 : Int) * (4374321765518660761 : Int) * (37792144217037969755363401459950530100351523284059807503323381491901330141844203813008738608793304093538143073536864000435606638112081 : Int) = (7005906770716697347456520939728111520536649985572080512182261668641702086168961769619560378906993762524036148561 : Int) * 2063009736662761772948806859379210260887282223253659120608584860251751240665898838867063777947583772867529857401 * 18318936428372182422681 := rfl
  have hBridge15 : (q11EdgeS003G022082P06LogP5 * (q11EdgeS003G022082P06LogY ^ 2)) = N3.frac (7005906770716697347456520939728111520536649985572080512182261668641702086168961769619560378906993762524036148561) (37792144217037969755363401459950530100351523284059807503323381491901330141844203813008738608793304093538143073536864000435606638112081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37792144217037969755363401459950530100351523284059807503323381491901330141844203813008738608793304093538143073536864000435606638112081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37792144217037969755363401459950530100351523284059807503323381491901330141844203813008738608793304093538143073536864000435606638112081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7005906770716697347456520939728111520536649985572080512182261668641702086168961769619560378906993762524036148561 : Int) * 37792144217037969755363401459950530100351523284059807503323381491901330141844203813008738608793304093538143073536864000435606638112081 = (7005906770716697347456520939728111520536649985572080512182261668641702086168961769619560378906993762524036148561 : Int) * 37792144217037969755363401459950530100351523284059807503323381491901330141844203813008738608793304093538143073536864000435606638112081 := rfl
  have hBridge19 : (q11EdgeS003G022082P06LogP5 * (q11EdgeS003G022082P06LogY ^ 2)) = q11EdgeS003G022082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P06LogY ^ 2) 5 q11EdgeS003G022082P06LogP5 q11EdgeS003G022082P06LogP6 q11EdgeS003G022082P06LogP5_exact hBridge19
def q11EdgeS003G022082P06LogPositive : QI := ⟨((728139765575 : Rat) / 1099511627776), ((728139765577 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G022082P06LogPositive_exact : logPos q11EdgeS003G022082P06LogArgument q11EdgeS003G022082P06LogK = q11EdgeS003G022082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G022082P06LogArgument q11EdgeS003G022082P06LogK q11EdgeS003G022082P06LogDown q11EdgeS003G022082P06LogUp q11EdgeS003G022082P06LogY q11EdgeS003G022082P06LogH0 q11EdgeS003G022082P06LogP6 q11EdgeS003G022082P06LogPositive
    q11EdgeS003G022082P06LogDown_exact q11EdgeS003G022082P06LogUp_exact q11EdgeS003G022082P06LogY_exact q11EdgeS003G022082P06LogH0_exact q11EdgeS003G022082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P06LogDown = N3.frac (66627988805) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G022082P06LogUp = N3.frac (1066047820881) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082P06LogY = N3.frac (-2091487931) (135347465541) := rfl
  have hBridge7 : q11EdgeS003G022082P06LogH0 = N3.frac (264773992399483061035171118815914855757310982072144121878533133708591265791065761313628202889374138524524398831844) (264752916205054427528430213620331983480534551984219587144768390398974742552123684321273184836606584184666331699795) := rfl
  have hBridge8 : q11EdgeS003G022082P06LogP6 = N3.frac (7005906770716697347456520939728111520536649985572080512182261668641702086168961769619560378906993762524036148561) (37792144217037969755363401459950530100351523284059807503323381491901330141844203813008738608793304093538143073536864000435606638112081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (66627988805 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66627988804 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G022082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (135347465541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135347465540 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-2091487931 : Int) * 1 < (0 : Int) * 135347465541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091487930 rfl
  have hBridge16 : q11EdgeS003G022082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G022082P06LogY) = N3.frac (2091487931) (135347465541) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-2091487931) (135347465541))
  have hInt18 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (264752916205054427528430213620331983480534551984219587144768390398974742552123684321273184836606584184666331699795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35833636202942864619933690135801151991111831518944033746853786297951269209302906760043484357919933368307841910320879719264095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-2091487931 : Int) * (264773992399483061035171118815914855757310982072144121878533133708591265791065761313628202889374138524524398831844 : Int) * (35833636202942864619933690135801151991111831518944033746853786297951269209302906760043484357919933368307841910320879719264095 : Int) = (-553771609546204552793996761523252931540021784017646802201545097135127903414027207414780092164345338867564927671832224474764 : Int) * 135347465541 * 264752916205054427528430213620331983480534551984219587144768390398974742552123684321273184836606584184666331699795 := rfl
  have hBridge22 : (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogH0) = N3.frac (-553771609546204552793996761523252931540021784017646802201545097135127903414027207414780092164345338867564927671832224474764) (35833636202942864619933690135801151991111831518944033746853786297951269209302906760043484357919933368307841910320879719264095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35833636202942864619933690135801151991111831518944033746853786297951269209302906760043484357919933368307841910320879719264095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35833636202942864619933690135801151991111831518944033746853786297951269209302906760043484357919933368307841910320879719264095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-553771609546204552793996761523252931540021784017646802201545097135127903414027207414780092164345338867564927671832224474764 : Int) * (35833636202942864619933690135801151991111831518944033746853786297951269209302906760043484357919933368307841910320879719264095 : Int) = (-1107543219092409105587993523046505863080043568035293604403090194270255806828054414829560184328690677735129855343664448949528 : Int) * 1 * 35833636202942864619933690135801151991111831518944033746853786297951269209302906760043484357919933368307841910320879719264095 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogH0)) = N3.frac (-1107543219092409105587993523046505863080043568035293604403090194270255806828054414829560184328690677735129855343664448949528) (35833636202942864619933690135801151991111831518944033746853786297951269209302906760043484357919933368307841910320879719264095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37792144217037969755363401459950530100351523284059807503323381491901330141844203813008738608793304093538143073536864000435606638112081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5115070937136049036552648179033203464322011069676143950639154619454712451945323017771781056385528005391688060414658529292161678441305740443300821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2091487931 : Int) * (7005906770716697347456520939728111520536649985572080512182261668641702086168961769619560378906993762524036148561 : Int) * (5115070937136049036552648179033203464322011069676143950639154619454712451945323017771781056385528005391688060414658529292161678441305740443300821 : Int) = (14652769456665156722385027092690123666624462087995330521789498752248041076519905567959712994009764425811301702123054517291 : Int) * 135347465541 * 37792144217037969755363401459950530100351523284059807503323381491901330141844203813008738608793304093538143073536864000435606638112081 := rfl
  have hBridge32 : ((-q11EdgeS003G022082P06LogY) * q11EdgeS003G022082P06LogP6) = N3.frac (14652769456665156722385027092690123666624462087995330521789498752248041076519905567959712994009764425811301702123054517291) (5115070937136049036552648179033203464322011069676143950639154619454712451945323017771781056385528005391688060414658529292161678441305740443300821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (135347465541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-2091487931 : Int) * (-2091487931 : Int) * (18318936428372182422681 : Int) = (4374321765518660761 : Int) * 135347465541 * 135347465541 := rfl
  have hBridge37 : (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) = N3.frac (4374321765518660761) (18318936428372182422681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G022082P06LogY ^ 2) = (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogY) := pow_two q11EdgeS003G022082P06LogY
  have hBridge39 : (q11EdgeS003G022082P06LogY ^ 2) = N3.frac (4374321765518660761) (18318936428372182422681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 18318936428372182422681 - (4374321765518660761 : Int) * 1) * (18318936428372182422681 : Int) = (18314562106606663761920 : Int) * 1 * 18318936428372182422681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G022082P06LogY ^ 2)) = N3.frac (18314562106606663761920) (18318936428372182422681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5115070937136049036552648179033203464322011069676143950639154619454712451945323017771781056385528005391688060414658529292161678441305740443300821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (18318936428372182422681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5113849525280618825403706569499013109243864318585244860059356102705605907441671162003880510204699726851554223247595893129636493440493449610526720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (18314562106606663761920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (14652769456665156722385027092690123666624462087995330521789498752248041076519905567959712994009764425811301702123054517291 : Int) * 18318936428372182422681 * (5113849525280618825403706569499013109243864318585244860059356102705605907441671162003880510204699726851554223247595893129636493440493449610526720 : Int) = (14652769456665156722385027092690123666624462087995330521789498752248041076519905567959712994009764425811301702123054517291 : Int) * 5115070937136049036552648179033203464322011069676143950639154619454712451945323017771781056385528005391688060414658529292161678441305740443300821 * (18314562106606663761920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G022082P06LogY) * q11EdgeS003G022082P06LogP6) / ((1 : Rat) - (q11EdgeS003G022082P06LogY ^ 2))) = N3.frac (14652769456665156722385027092690123666624462087995330521789498752248041076519905567959712994009764425811301702123054517291) (5113849525280618825403706569499013109243864318585244860059356102705605907441671162003880510204699726851554223247595893129636493440493449610526720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5113849525280618825403706569499013109243864318585244860059356102705605907441671162003880510204699726851554223247595893129636493440493449610526720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2556924762640309412701853284749506554621932159292622430029678051352802953720835581001940255102349863425777111623797946564818246720246724805263360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (14652769456665156722385027092690123666624462087995330521789498752248041076519905567959712994009764425811301702123054517291 : Int) * (2556924762640309412701853284749506554621932159292622430029678051352802953720835581001940255102349863425777111623797946564818246720246724805263360 : Int) = (14652769456665156722385027092690123666624462087995330521789498752248041076519905567959712994009764425811301702123054517291 : Int) * 1 * 5113849525280618825403706569499013109243864318585244860059356102705605907441671162003880510204699726851554223247595893129636493440493449610526720 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G022082P06LogY) * q11EdgeS003G022082P06LogP6) / ((1 : Rat) - (q11EdgeS003G022082P06LogY ^ 2)))) = N3.frac (14652769456665156722385027092690123666624462087995330521789498752248041076519905567959712994009764425811301702123054517291) (2556924762640309412701853284749506554621932159292622430029678051352802953720835581001940255102349863425777111623797946564818246720246724805263360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G022082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G022082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G022082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G022082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1066047820881 : Int) * 68719476736 - (66627988805 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS003G022082P06LogUp - q11EdgeS003G022082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1066047820880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (66627988805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (1066047820880 : Int) = (1 : Int) * 1099511627776 * (66627988805 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G022082P06LogUp - q11EdgeS003G022082P06LogDown) / q11EdgeS003G022082P06LogDown) = N3.frac (1) (1066047820880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (35833636202942864619933690135801151991111831518944033746853786297951269209302906760043484357919933368307841910320879719264095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2556924762640309412701853284749506554621932159292622430029678051352802953720835581001940255102349863425777111623797946564818246720246724805263360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5625234477808680707944077226448914420168250750443769346065291712976166498185838278204268561225169699536709645572355482442600142784542794571579392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1107543219092409105587993523046505863080043568035293604403090194270255806828054414829560184328690677735129855343664448949528 : Int) * 2556924762640309412701853284749506554621932159292622430029678051352802953720835581001940255102349863425777111623797946564818246720246724805263360 - (14652769456665156722385027092690123666624462087995330521789498752248041076519905567959712994009764425811301702123054517291 : Int) * 35833636202942864619933690135801151991111831518944033746853786297951269209302906760043484357919933368307841910320879719264095) * (5625234477808680707944077226448914420168250750443769346065291712976166498185838278204268561225169699536709645572355482442600142784542794571579392 : Int) = (-173864306329877124456330579251713079915777057133681319302181840410831592264193066558464943242776159952996590825808251087104412615949120280124101 : Int) * 35833636202942864619933690135801151991111831518944033746853786297951269209302906760043484357919933368307841910320879719264095 * 2556924762640309412701853284749506554621932159292622430029678051352802953720835581001940255102349863425777111623797946564818246720246724805263360 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P06LogY) * q11EdgeS003G022082P06LogP6) / ((1 : Rat) - (q11EdgeS003G022082P06LogY ^ 2))))) = N3.frac (-173864306329877124456330579251713079915777057133681319302181840410831592264193066558464943242776159952996590825808251087104412615949120280124101) (5625234477808680707944077226448914420168250750443769346065291712976166498185838278204268561225169699536709645572355482442600142784542794571579392) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G022082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5625234477808680707944077226448914420168250750443769346065291712976166498185838278204268561225169699536709645572355482442600142784542794571579392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2682320822624531129810370076393563470920682311269650147469182831276019333928031100370535164463600969093661139284303418370533057586928746496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-173864306329877124456330579251713079915777057133681319302181840410831592264193066558464943242776159952996590825808251087104412615949120280124101 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5625234477808680707944077226448914420168250750443769346065291712976166498185838278204268561225169699536709645572355482442600142784542794571579392) * (2682320822624531129810370076393563470920682311269650147469182831276019333928031100370535164463600969093661139284303418370533057586928746496000000000000000000000 : Int) = (1776338153816130708692201751280726574412184542281229716849469224385393687663365056842831543822154640649659186600153561384975615930839592580787972346389508537207 : Int) * 5625234477808680707944077226448914420168250750443769346065291712976166498185838278204268561225169699536709645572355482442600142784542794571579392 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P06LogY) * q11EdgeS003G022082P06LogP6) / ((1 : Rat) - (q11EdgeS003G022082P06LogY ^ 2))))) + ((q11EdgeS003G022082P06LogK : Rat) * L2.lo)) = N3.frac (1776338153816130708692201751280726574412184542281229716849469224385393687663365056842831543822154640649659186600153561384975615930839592580787972346389508537207) (2682320822624531129810370076393563470920682311269650147469182831276019333928031100370535164463600969093661139284303418370533057586928746496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (35833636202942864619933690135801151991111831518944033746853786297951269209302906760043484357919933368307841910320879719264095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2556924762640309412701853284749506554621932159292622430029678051352802953720835581001940255102349863425777111623797946564818246720246724805263360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (28126172389043403539720386132244572100841253752218846730326458564880832490929191391021342806125848497683548227861777412213000713922713972857896960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1107543219092409105587993523046505863080043568035293604403090194270255806828054414829560184328690677735129855343664448949528 : Int) * 2556924762640309412701853284749506554621932159292622430029678051352802953720835581001940255102349863425777111623797946564818246720246724805263360 + (14652769456665156722385027092690123666624462087995330521789498752248041076519905567959712994009764425811301702123054517291 : Int) * 35833636202942864619933690135801151991111831518944033746853786297951269209302906760043484357919933368307841910320879719264095) * (28126172389043403539720386132244572100841253752218846730326458564880832490929191391021342806125848497683548227861777412213000713922713972857896960 : Int) = (-869321531649385622281330535330518766130992815072367413790243463888222064049485963819775259310197361842487840443173040618154214442298894201240103 : Int) * 35833636202942864619933690135801151991111831518944033746853786297951269209302906760043484357919933368307841910320879719264095 * 2556924762640309412701853284749506554621932159292622430029678051352802953720835581001940255102349863425777111623797946564818246720246724805263360 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P06LogY) * q11EdgeS003G022082P06LogP6) / ((1 : Rat) - (q11EdgeS003G022082P06LogY ^ 2))))) = N3.frac (-869321531649385622281330535330518766130992815072367413790243463888222064049485963819775259310197361842487840443173040618154214442298894201240103) (28126172389043403539720386132244572100841253752218846730326458564880832490929191391021342806125848497683548227861777412213000713922713972857896960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (28126172389043403539720386132244572100841253752218846730326458564880832490929191391021342806125848497683548227861777412213000713922713972857896960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1066047820880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4018024627006200505674340876034938871548750536031263818618065509268690355847027341574477543732264071097649746837396773173285816274673424693985280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-869321531649385622281330535330518766130992815072367413790243463888222064049485963819775259310197361842487840443173040618154214442298894201240103 : Int) * 1066047820880 + (1 : Int) * 28126172389043403539720386132244572100841253752218846730326458564880832490929191391021342806125848497683548227861777412213000713922713972857896960) * (4018024627006200505674340876034938871548750536031263818618065509268690355847027341574477543732264071097649746837396773173285816274673424693985280 : Int) = (-124188790231857432678841475108461766537361494074151656687115761060022155557025171654523459162874135327984295433023545299773058962936031027637473 : Int) * 28126172389043403539720386132244572100841253752218846730326458564880832490929191391021342806125848497683548227861777412213000713922713972857896960 * 1066047820880 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P06LogY) * q11EdgeS003G022082P06LogP6) / ((1 : Rat) - (q11EdgeS003G022082P06LogY ^ 2))))) + ((q11EdgeS003G022082P06LogUp - q11EdgeS003G022082P06LogDown) / q11EdgeS003G022082P06LogDown)) = N3.frac (-124188790231857432678841475108461766537361494074151656687115761060022155557025171654523459162874135327984295433023545299773058962936031027637473) (4018024627006200505674340876034938871548750536031263818618065509268690355847027341574477543732264071097649746837396773173285816274673424693985280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G022082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4018024627006200505674340876034938871548750536031263818618065509268690355847027341574477543732264071097649746837396773173285816274673424693985280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (383188688946361589972910010913366210131526044467092878209883261610859904846861585767219309209085852727665877040614774052933293940989820928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-124188790231857432678841475108461766537361494074151656687115761060022155557025171654523459162874135327984295433023545299773058962936031027637473 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4018024627006200505674340876034938871548750536031263818618065509268690355847027341574477543732264071097649746837396773173285816274673424693985280) * (383188688946361589972910010913366210131526044467092878209883261610859904846861585767219309209085852727665877040614774052933293940989820928000000000000000000000 : Int) = (253762593402663834892466820013833290130961055746792614631018373525859389080389872526656976747693842323830257707165697570023075009346222576676702276295252759279 : Int) * 4018024627006200505674340876034938871548750536031263818618065509268690355847027341574477543732264071097649746837396773173285816274673424693985280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P06LogY) * q11EdgeS003G022082P06LogP6) / ((1 : Rat) - (q11EdgeS003G022082P06LogY ^ 2))))) + ((q11EdgeS003G022082P06LogUp - q11EdgeS003G022082P06LogDown) / q11EdgeS003G022082P06LogDown)) + ((q11EdgeS003G022082P06LogK : Rat) * L2.hi)) = N3.frac (253762593402663834892466820013833290130961055746792614631018373525859389080389872526656976747693842323830257707165697570023075009346222576676702276295252759279) (383188688946361589972910010913366210131526044467092878209883261610859904846861585767219309209085852727665877040614774052933293940989820928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2682320822624531129810370076393563470920682311269650147469182831276019333928031100370535164463600969093661139284303418370533057586928746496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (728139765575 : Int) * 2682320822624531129810370076393563470920682311269650147469182831276019333928031100370535164463600969093661139284303418370533057586928746496000000000000000000000 ≤ (1776338153816130708692201751280726574412184542281229716849469224385393687663365056842831543822154640649659186600153561384975615930839592580787972346389508537207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 221288615730458078865421412852468904808143353668514963464910755817634225869707855035845336097868221406855200466987423051365219024793584101202648273117230661632 rfl
  have hInt115 : (1776338153816130708692201751280726574412184542281229716849469224385393687663365056842831543822154640649659186600153561384975615930839592580787972346389508537207 : Int) * 1099511627776 < ((728139765575 : Int)+1) * 2682320822624531129810370076393563470920682311269650147469182831276019333928031100370535164463600969093661139284303418370533057586928746496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2461032206894073050944948663541094566112538957601135184004272075458385108058323245334689828365732747686805938817315995319167838562135162394797351726882769338367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P06LogY) * q11EdgeS003G022082P06LogP6) / ((1 : Rat) - (q11EdgeS003G022082P06LogY ^ 2))))) + ((q11EdgeS003G022082P06LogK : Rat) * L2.lo))) = N3.frac (728139765575) 1099511627776 := root129_rdn_cert (728139765575 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (383188688946361589972910010913366210131526044467092878209883261610859904846861585767219309209085852727665877040614774052933293940989820928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((728139765577 : Int)-1) * 383188688946361589972910010913366210131526044467092878209883261610859904846861585767219309209085852727665877040614774052933293940989820928000000000000000000000 < (253762593402663834892466820013833290130961055746792614631018373525859389080389872526656976747693842323830257707165697570023075009346222576676702276295252759279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43641156137371656478181779181736474011866818082568860323830066100927222627068542559408253185797288719643464741542880049382210922463117777117860136208778133503 rfl
  have hInt119 : (253762593402663834892466820013833290130961055746792614631018373525859389080389872526656976747693842323830257707165697570023075009346222576676702276295252759279 : Int) * 1099511627776 ≤ (728139765577 : Int) * 383188688946361589972910010913366210131526044467092878209883261610859904846861585767219309209085852727665877040614774052933293940989820928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 339547532808989933494728231731629736119659226384524017886053195509932682219793043207811056023288564008022412299071894003551083018526703150882139863791221866496 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P06LogY) * q11EdgeS003G022082P06LogP6) / ((1 : Rat) - (q11EdgeS003G022082P06LogY ^ 2))))) + ((q11EdgeS003G022082P06LogUp - q11EdgeS003G022082P06LogDown) / q11EdgeS003G022082P06LogDown)) + ((q11EdgeS003G022082P06LogK : Rat) * L2.hi))) = N3.frac (728139765577) 1099511627776 := root129_rup_cert (728139765577 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G022082P06LogPositive.lo = N3.frac (728139765575) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G022082P06LogPositive.hi = N3.frac (728139765577) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (728139765575 : Int) * 1099511627776 = (728139765575 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P06LogY) * q11EdgeS003G022082P06LogP6) / ((1 : Rat) - (q11EdgeS003G022082P06LogY ^ 2))))) + ((q11EdgeS003G022082P06LogK : Rat) * L2.lo))) = q11EdgeS003G022082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (728139765577 : Int) * 1099511627776 = (728139765577 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G022082P06LogY * q11EdgeS003G022082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P06LogY) * q11EdgeS003G022082P06LogP6) / ((1 : Rat) - (q11EdgeS003G022082P06LogY ^ 2))))) + ((q11EdgeS003G022082P06LogUp - q11EdgeS003G022082P06LogDown) / q11EdgeS003G022082P06LogDown)) + ((q11EdgeS003G022082P06LogK : Rat) * L2.hi))) = q11EdgeS003G022082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G022082P06LogValue : QI := ⟨((728139765575 : Rat) / 1099511627776), ((728139765577 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G022082P06LogValue_exact : logI q11EdgeS003G022082P06LogArgument = q11EdgeS003G022082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G022082P06LogArgument q11EdgeS003G022082P06LogK q11EdgeS003G022082P06LogPositive q11EdgeS003G022082P06LogValue q11EdgeS003G022082P06LogK_exact q11EdgeS003G022082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P06LogArgument = N3.frac (50499214295268618563227355535577850206411441) (26042205717066336838811277728069436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26042205717066336838811277728069436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26042205717066336838811277728069436024999999 rfl
  have hInt7 : (0 : Int) * 26042205717066336838811277728069436025000000 < (50499214295268618563227355535577850206411441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50499214295268618563227355535577850206411440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G022082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082P06LogPositive.lo = N3.frac (728139765575) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G022082P06LogPositive.hi = N3.frac (728139765577) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G022082P06LogValue.lo = N3.frac (728139765575) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G022082P06LogValue.hi = N3.frac (728139765577) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (728139765575 : Int) * 1099511627776 = (728139765575 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G022082P06LogPositive.lo = q11EdgeS003G022082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (728139765577 : Int) * 1099511627776 = (728139765577 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G022082P06LogPositive.hi = q11EdgeS003G022082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G022082P06AtanMagnitude : Rat := ((6913349455279444860729 : Rat) / 1644631753450000000000)
def q11EdgeS003G022082P06AtanReduced : Rat := ((1644631753450000000000 : Rat) / 6913349455279444860729)
def q11EdgeS003G022082P06AtanRatio : Rat := ((-334822441479444860729 : Rat) / 29298029574567779442916)
def q11EdgeS003G022082P06AtanDown : Rat := ((-6282694997 : Rat) / 549755813888)
def q11EdgeS003G022082P06AtanUp : Rat := ((-12565389993 : Rat) / 1099511627776)
def q11EdgeS003G022082P06AtanIndex : Nat := 1
theorem q11EdgeS003G022082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G022082P06AtanArgument = q11EdgeS003G022082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G022082P06AtanArgument = N3.frac (6913349455279444860729) (1644631753450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (0 : Int) * 1644631753450000000000 ≤ (6913349455279444860729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6913349455279444860729 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G022082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G022082P06AtanMagnitude = N3.frac (6913349455279444860729) (1644631753450000000000) := rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6913349455279444860729 : Int) * 1644631753450000000000 = (6913349455279444860729 : Int) * 1644631753450000000000 := rfl
  have hBridge11 : q11EdgeS003G022082P06AtanArgument = q11EdgeS003G022082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G022082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G022082P06AtanMagnitude = q11EdgeS003G022082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G022082P06AtanMagnitude = N3.frac (6913349455279444860729) (1644631753450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt5 : (1 : Int) * 1644631753450000000000 < (6913349455279444860729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5268717701829444860728 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G022082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1644631753450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6913349455279444860729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6913349455279444860729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1644631753450000000000 * (6913349455279444860729 : Int) = (1644631753450000000000 : Int) * 1 * (6913349455279444860729 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G022082P06AtanMagnitude) = N3.frac (1644631753450000000000) (6913349455279444860729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G022082P06AtanReduced = N3.frac (1644631753450000000000) (6913349455279444860729) := rfl
  have hInt14 : (6913349455279444860729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6913349455279444860729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1644631753450000000000 : Int) * 6913349455279444860729 = (1644631753450000000000 : Int) * 6913349455279444860729 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G022082P06AtanMagnitude) = q11EdgeS003G022082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G022082P06AtanIndex_exact : atIdx q11EdgeS003G022082P06AtanReduced = q11EdgeS003G022082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G022082P06AtanReduced = N3.frac (1644631753450000000000) (6913349455279444860729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6913349455279444860729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6913349455279444860728 rfl
  have hInt12 : (1 : Int) * 6913349455279444860729 ≤ (1644631753450000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6243704572320555139271 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G022082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6913349455279444860729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6913349455279444860728 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1644631753450000000000 : Int) * 8 < (3 : Int) * 6913349455279444860729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7582994338238334582186 rfl
  have hBridge25 : q11EdgeS003G022082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G022082P06AtanIndex]
theorem q11EdgeS003G022082P06AtanRatio_exact : (q11EdgeS003G022082P06AtanReduced - (q11EdgeS003G022082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G022082P06AtanReduced * ((q11EdgeS003G022082P06AtanIndex : Rat) / 4)) = q11EdgeS003G022082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G022082P06AtanReduced = N3.frac (1644631753450000000000) (6913349455279444860729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G022082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G022082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G022082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G022082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6913349455279444860729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27653397821117779442916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1644631753450000000000 : Int) * 4 - (1 : Int) * 6913349455279444860729) * (27653397821117779442916 : Int) = (-334822441479444860729 : Int) * 6913349455279444860729 * 4 := rfl
  have hBridge16 : (q11EdgeS003G022082P06AtanReduced - ((q11EdgeS003G022082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-334822441479444860729) (27653397821117779442916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6913349455279444860729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6913349455279444860729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1644631753450000000000 : Int) * (1 : Int) * (6913349455279444860729 : Int) = (411157938362500000000 : Int) * 6913349455279444860729 * 4 := rfl
  have hBridge22 : (q11EdgeS003G022082P06AtanReduced * ((q11EdgeS003G022082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (411157938362500000000) (6913349455279444860729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6913349455279444860729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6913349455279444860729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6913349455279444860729 + (411157938362500000000 : Int) * 1) * (6913349455279444860729 : Int) = (7324507393641944860729 : Int) * 1 * 6913349455279444860729 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G022082P06AtanReduced * ((q11EdgeS003G022082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7324507393641944860729) (6913349455279444860729) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27653397821117779442916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6913349455279444860729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29298029574567779442916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7324507393641944860729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-334822441479444860729 : Int) * 6913349455279444860729 * (29298029574567779442916 : Int) = (-334822441479444860729 : Int) * 27653397821117779442916 * (7324507393641944860729 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082P06AtanReduced - ((q11EdgeS003G022082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082P06AtanReduced * ((q11EdgeS003G022082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-334822441479444860729) (29298029574567779442916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G022082P06AtanRatio = N3.frac (-334822441479444860729) (29298029574567779442916) := rfl
  have hInt35 : (29298029574567779442916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29298029574567779442916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-334822441479444860729 : Int) * 29298029574567779442916 = (-334822441479444860729 : Int) * 29298029574567779442916 := rfl
  have hBridge38 : ((q11EdgeS003G022082P06AtanReduced - ((q11EdgeS003G022082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082P06AtanReduced * ((q11EdgeS003G022082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G022082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G022082P06AtanDown_exact : rdn q11EdgeS003G022082P06AtanRatio = q11EdgeS003G022082P06AtanDown := by
  have hBridge1 : q11EdgeS003G022082P06AtanRatio = N3.frac (-334822441479444860729) (29298029574567779442916) := rfl
  have hInt2 : 0 < (29298029574567779442916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-12565389994 : Int) * 29298029574567779442916 ≤ (-334822441479444860729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13191132221835192573800 rfl
  have hInt4 : (-334822441479444860729 : Int) * 1099511627776 < ((-12565389994 : Int)+1) * 29298029574567779442916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16106897352732586869115 rfl
  have hBridge5 : (rdn q11EdgeS003G022082P06AtanRatio) = N3.frac (-12565389994) 1099511627776 := root129_rdn_cert (-12565389994 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082P06AtanDown = N3.frac (-6282694997) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-12565389994 : Int) * 549755813888 = (-6282694997 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G022082P06AtanRatio) = q11EdgeS003G022082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G022082P06AtanUp_exact : rup q11EdgeS003G022082P06AtanRatio = q11EdgeS003G022082P06AtanUp := by
  have hBridge1 : q11EdgeS003G022082P06AtanRatio = N3.frac (-334822441479444860729) (29298029574567779442916) := rfl
  have hInt2 : 0 < (29298029574567779442916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-12565389993 : Int)-1) * 29298029574567779442916 < (-334822441479444860729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13191132221835192573799 rfl
  have hInt4 : (-334822441479444860729 : Int) * 1099511627776 ≤ (-12565389993 : Int) * 29298029574567779442916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16106897352732586869116 rfl
  have hBridge5 : (rup q11EdgeS003G022082P06AtanRatio) = N3.frac (-12565389993) 1099511627776 := root129_rup_cert (-12565389993 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082P06AtanUp = N3.frac (-12565389993) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-12565389993 : Int) * 1099511627776 = (-12565389993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G022082P06AtanRatio) = q11EdgeS003G022082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G022082P06AtanH0 : Rat := ((8737408530857949394667988652815870177791179387847325033420401589885232946693744003855043349216994570493014751274055707837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G022082P06AtanH1 : Rat := ((9636217661127711157218071496849884087626515266696879237457195053129988144349815763152410739533147 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G022082P06AtanH2 : Rat := ((19129856308337156754544526098604854240927083263843693763475606537292658637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G022082P06AtanH3 : Rat := ((9042122887816123209451171972790347409516966949775 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G022082P06AtanH4 : Rat := ((3324190753632402270971903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G022082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082P06AtanP1 : Rat := ((39472256425328830009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G022082P06AtanP2 : Rat := ((1558059027306913105496074244824818940081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G022082P06AtanP3 : Rat := ((61500105451656887839305982904805974450464355685915205690729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G022082P06AtanP4 : Rat := ((2427547932572564198139719234748278765293068702678651723965453031444344268286561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G022082P06AtanP5 : Rat := ((95820794479281114557261273289916191410250147726399653890772119268964170509805052182144193268209049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G022082P06AtanP6 : Rat := ((3782262970564917256175026484234969529616050805281256159176929360751736763496610558103518132904806327345072745996551441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G022082P06AtanH6_exact : hsum (-q11EdgeS003G022082P06AtanDown ^ 2) 6 0 = q11EdgeS003G022082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G022082P06AtanDown = N3.frac (-6282694997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6282694997 : Int) * (-6282694997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39472256425328830009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P06AtanDown ^ 2) = (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) := pow_two q11EdgeS003G022082P06AtanDown
  have hBridge8 : (q11EdgeS003G022082P06AtanDown ^ 2) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P06AtanDown ^ 2)) = N3.frac (-39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G022082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G022082P06AtanH5_exact : hsum (-q11EdgeS003G022082P06AtanDown ^ 2) 5 1 = q11EdgeS003G022082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G022082P06AtanDown = N3.frac (-6282694997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6282694997 : Int) * (-6282694997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39472256425328830009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P06AtanDown ^ 2) = (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) := pow_two q11EdgeS003G022082P06AtanDown
  have hBridge8 : (q11EdgeS003G022082P06AtanDown ^ 2) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P06AtanDown ^ 2)) = N3.frac (-39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-39472256425328830009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P06AtanDown ^ 2)) * q11EdgeS003G022082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082P06AtanDown ^ 2)) * q11EdgeS003G022082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082P06AtanDown ^ 2)) * q11EdgeS003G022082P06AtanH6)) = q11EdgeS003G022082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P06AtanDown ^ 2) 5 0 q11EdgeS003G022082P06AtanH6 q11EdgeS003G022082P06AtanH5 q11EdgeS003G022082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_118534f5ae3a691d : q11EdgeS003G022082P06AtanH4 = N3.frac (3324190753632402270971903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G022082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P06AtanH4_exact : hsum (-q11EdgeS003G022082P06AtanDown ^ 2) 4 2 = q11EdgeS003G022082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G022082P06AtanDown = N3.frac (-6282694997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6282694997 : Int) * (-6282694997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39472256425328830009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P06AtanDown ^ 2) = (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) := pow_two q11EdgeS003G022082P06AtanDown
  have hBridge8 : (q11EdgeS003G022082P06AtanDown ^ 2) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P06AtanDown ^ 2)) = N3.frac (-39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P06AtanH4 = N3.frac (3324190753632402270971903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_118534f5ae3a691d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-39472256425328830009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-39472256425328830009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P06AtanDown ^ 2)) * q11EdgeS003G022082P06AtanH5) = N3.frac (-39472256425328830009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-39472256425328830009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324190753632402270971903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082P06AtanDown ^ 2)) * q11EdgeS003G022082P06AtanH5)) = N3.frac (3324190753632402270971903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324190753632402270971903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324190753632402270971903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082P06AtanDown ^ 2)) * q11EdgeS003G022082P06AtanH5)) = q11EdgeS003G022082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P06AtanDown ^ 2) 4 1 q11EdgeS003G022082P06AtanH5 q11EdgeS003G022082P06AtanH4 q11EdgeS003G022082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ae7b18b1d59219ad : q11EdgeS003G022082P06AtanH3 = N3.frac (9042122887816123209451171972790347409516966949775) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G022082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P06AtanH3_exact : hsum (-q11EdgeS003G022082P06AtanDown ^ 2) 3 3 = q11EdgeS003G022082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G022082P06AtanDown = N3.frac (-6282694997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6282694997 : Int) * (-6282694997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39472256425328830009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P06AtanDown ^ 2) = (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) := pow_two q11EdgeS003G022082P06AtanDown
  have hBridge8 : (q11EdgeS003G022082P06AtanDown ^ 2) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P06AtanDown ^ 2)) = N3.frac (-39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P06AtanH3 = N3.frac (9042122887816123209451171972790347409516966949775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ae7b18b1d59219ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P06AtanH4 = N3.frac (3324190753632402270971903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_118534f5ae3a691d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-39472256425328830009 : Int) * (3324190753632402270971903 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-131213309834085276303989948807682086302237127 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P06AtanDown ^ 2)) * q11EdgeS003G022082P06AtanH4) = N3.frac (-131213309834085276303989948807682086302237127) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-131213309834085276303989948807682086302237127 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042122887816123209451171972790347409516966949775 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082P06AtanDown ^ 2)) * q11EdgeS003G022082P06AtanH4)) = N3.frac (9042122887816123209451171972790347409516966949775) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042122887816123209451171972790347409516966949775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042122887816123209451171972790347409516966949775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082P06AtanDown ^ 2)) * q11EdgeS003G022082P06AtanH4)) = q11EdgeS003G022082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P06AtanDown ^ 2) 3 2 q11EdgeS003G022082P06AtanH4 q11EdgeS003G022082P06AtanH3 q11EdgeS003G022082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c5ede1b1dcc2e7cb : q11EdgeS003G022082P06AtanH2 = N3.frac (19129856308337156754544526098604854240927083263843693763475606537292658637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G022082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P06AtanH2_exact : hsum (-q11EdgeS003G022082P06AtanDown ^ 2) 2 4 = q11EdgeS003G022082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G022082P06AtanDown = N3.frac (-6282694997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6282694997 : Int) * (-6282694997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39472256425328830009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P06AtanDown ^ 2) = (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) := pow_two q11EdgeS003G022082P06AtanDown
  have hBridge8 : (q11EdgeS003G022082P06AtanDown ^ 2) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P06AtanDown ^ 2)) = N3.frac (-39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P06AtanH2 = N3.frac (19129856308337156754544526098604854240927083263843693763475606537292658637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c5ede1b1dcc2e7cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P06AtanH3 = N3.frac (9042122887816123209451171972790347409516966949775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ae7b18b1d59219ad
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-39472256425328830009 : Int) * (9042122887816123209451171972790347409516966949775 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-356912993257212844923430325412062653478161402523553486982122215797975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P06AtanDown ^ 2)) * q11EdgeS003G022082P06AtanH3) = N3.frac (-356912993257212844923430325412062653478161402523553486982122215797975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-356912993257212844923430325412062653478161402523553486982122215797975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19129856308337156754544526098604854240927083263843693763475606537292658637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082P06AtanDown ^ 2)) * q11EdgeS003G022082P06AtanH3)) = N3.frac (19129856308337156754544526098604854240927083263843693763475606537292658637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19129856308337156754544526098604854240927083263843693763475606537292658637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19129856308337156754544526098604854240927083263843693763475606537292658637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082P06AtanDown ^ 2)) * q11EdgeS003G022082P06AtanH3)) = q11EdgeS003G022082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P06AtanDown ^ 2) 2 3 q11EdgeS003G022082P06AtanH3 q11EdgeS003G022082P06AtanH2 q11EdgeS003G022082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_312fa3557050cf5c : q11EdgeS003G022082P06AtanH1 = N3.frac (9636217661127711157218071496849884087626515266696879237457195053129988144349815763152410739533147) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G022082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P06AtanH1_exact : hsum (-q11EdgeS003G022082P06AtanDown ^ 2) 1 5 = q11EdgeS003G022082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G022082P06AtanDown = N3.frac (-6282694997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6282694997 : Int) * (-6282694997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39472256425328830009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P06AtanDown ^ 2) = (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) := pow_two q11EdgeS003G022082P06AtanDown
  have hBridge8 : (q11EdgeS003G022082P06AtanDown ^ 2) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P06AtanDown ^ 2)) = N3.frac (-39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P06AtanH1 = N3.frac (9636217661127711157218071496849884087626515266696879237457195053129988144349815763152410739533147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_312fa3557050cf5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P06AtanH2 = N3.frac (19129856308337156754544526098604854240927083263843693763475606537292658637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c5ede1b1dcc2e7cb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-39472256425328830009 : Int) * (19129856308337156754544526098604854240927083263843693763475606537292658637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-755098593582378587592841532274866928655527529425251952309075911667259074558593396500238637733 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P06AtanDown ^ 2)) * q11EdgeS003G022082P06AtanH2) = N3.frac (-755098593582378587592841532274866928655527529425251952309075911667259074558593396500238637733) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-755098593582378587592841532274866928655527529425251952309075911667259074558593396500238637733 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636217661127711157218071496849884087626515266696879237457195053129988144349815763152410739533147 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082P06AtanDown ^ 2)) * q11EdgeS003G022082P06AtanH2)) = N3.frac (9636217661127711157218071496849884087626515266696879237457195053129988144349815763152410739533147) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636217661127711157218071496849884087626515266696879237457195053129988144349815763152410739533147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636217661127711157218071496849884087626515266696879237457195053129988144349815763152410739533147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082P06AtanDown ^ 2)) * q11EdgeS003G022082P06AtanH2)) = q11EdgeS003G022082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P06AtanDown ^ 2) 1 4 q11EdgeS003G022082P06AtanH2 q11EdgeS003G022082P06AtanH1 q11EdgeS003G022082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e87896ed5fbde8bb : q11EdgeS003G022082P06AtanH0 = N3.frac (8737408530857949394667988652815870177791179387847325033420401589885232946693744003855043349216994570493014751274055707837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G022082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P06AtanH0_exact : hsum (-q11EdgeS003G022082P06AtanDown ^ 2) 0 6 = q11EdgeS003G022082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G022082P06AtanDown = N3.frac (-6282694997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6282694997 : Int) * (-6282694997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39472256425328830009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P06AtanDown ^ 2) = (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) := pow_two q11EdgeS003G022082P06AtanDown
  have hBridge8 : (q11EdgeS003G022082P06AtanDown ^ 2) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P06AtanDown ^ 2)) = N3.frac (-39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P06AtanH0 = N3.frac (8737408530857949394667988652815870177791179387847325033420401589885232946693744003855043349216994570493014751274055707837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e87896ed5fbde8bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P06AtanH1 = N3.frac (9636217661127711157218071496849884087626515266696879237457195053129988144349815763152410739533147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_312fa3557050cf5c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-39472256425328830009 : Int) * (9636217661127711157218071496849884087626515266696879237457195053129988144349815763152410739533147 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-380363254490315447011279791977619623303592771092419663811955440298313353477421332184335466284322012263071856383808323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P06AtanDown ^ 2)) * q11EdgeS003G022082P06AtanH1) = N3.frac (-380363254490315447011279791977619623303592771092419663811955440298313353477421332184335466284322012263071856383808323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-380363254490315447011279791977619623303592771092419663811955440298313353477421332184335466284322012263071856383808323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737408530857949394667988652815870177791179387847325033420401589885232946693744003855043349216994570493014751274055707837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082P06AtanDown ^ 2)) * q11EdgeS003G022082P06AtanH1)) = N3.frac (8737408530857949394667988652815870177791179387847325033420401589885232946693744003855043349216994570493014751274055707837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737408530857949394667988652815870177791179387847325033420401589885232946693744003855043349216994570493014751274055707837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737408530857949394667988652815870177791179387847325033420401589885232946693744003855043349216994570493014751274055707837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082P06AtanDown ^ 2)) * q11EdgeS003G022082P06AtanH1)) = q11EdgeS003G022082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P06AtanDown ^ 2) 0 5 q11EdgeS003G022082P06AtanH1 q11EdgeS003G022082P06AtanH0 q11EdgeS003G022082P06AtanH1_exact hBridge33
theorem q11EdgeS003G022082P06AtanP0_exact : (q11EdgeS003G022082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G022082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G022082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5e6a1642e6894214 : q11EdgeS003G022082P06AtanP1 = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G022082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P06AtanP1_exact : (q11EdgeS003G022082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G022082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G022082P06AtanP1 = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5e6a1642e6894214
  have hBridge2 : q11EdgeS003G022082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082P06AtanDown = N3.frac (-6282694997) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6282694997 : Int) * (-6282694997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39472256425328830009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P06AtanDown ^ 2) = (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) := pow_two q11EdgeS003G022082P06AtanDown
  have hBridge10 : (q11EdgeS003G022082P06AtanDown ^ 2) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (39472256425328830009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39472256425328830009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P06AtanP0 * (q11EdgeS003G022082P06AtanDown ^ 2)) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39472256425328830009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (39472256425328830009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P06AtanP0 * (q11EdgeS003G022082P06AtanDown ^ 2)) = q11EdgeS003G022082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P06AtanDown ^ 2) 0 q11EdgeS003G022082P06AtanP0 q11EdgeS003G022082P06AtanP1 q11EdgeS003G022082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_35e10a1e577584f2 : q11EdgeS003G022082P06AtanP2 = N3.frac (1558059027306913105496074244824818940081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G022082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P06AtanP2_exact : (q11EdgeS003G022082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G022082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G022082P06AtanP2 = N3.frac (1558059027306913105496074244824818940081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_35e10a1e577584f2
  have hBridge2 : q11EdgeS003G022082P06AtanP1 = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5e6a1642e6894214
  have hBridge3 : q11EdgeS003G022082P06AtanDown = N3.frac (-6282694997) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6282694997 : Int) * (-6282694997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39472256425328830009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P06AtanDown ^ 2) = (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) := pow_two q11EdgeS003G022082P06AtanDown
  have hBridge10 : (q11EdgeS003G022082P06AtanDown ^ 2) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39472256425328830009 : Int) * (39472256425328830009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1558059027306913105496074244824818940081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P06AtanP1 * (q11EdgeS003G022082P06AtanDown ^ 2)) = N3.frac (1558059027306913105496074244824818940081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1558059027306913105496074244824818940081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1558059027306913105496074244824818940081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P06AtanP1 * (q11EdgeS003G022082P06AtanDown ^ 2)) = q11EdgeS003G022082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P06AtanDown ^ 2) 1 q11EdgeS003G022082P06AtanP1 q11EdgeS003G022082P06AtanP2 q11EdgeS003G022082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a26d1a72771a6897 : q11EdgeS003G022082P06AtanP3 = N3.frac (61500105451656887839305982904805974450464355685915205690729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G022082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P06AtanP3_exact : (q11EdgeS003G022082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G022082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G022082P06AtanP3 = N3.frac (61500105451656887839305982904805974450464355685915205690729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a26d1a72771a6897
  have hBridge2 : q11EdgeS003G022082P06AtanP2 = N3.frac (1558059027306913105496074244824818940081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_35e10a1e577584f2
  have hBridge3 : q11EdgeS003G022082P06AtanDown = N3.frac (-6282694997) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6282694997 : Int) * (-6282694997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39472256425328830009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P06AtanDown ^ 2) = (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) := pow_two q11EdgeS003G022082P06AtanDown
  have hBridge10 : (q11EdgeS003G022082P06AtanDown ^ 2) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1558059027306913105496074244824818940081 : Int) * (39472256425328830009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (61500105451656887839305982904805974450464355685915205690729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P06AtanP2 * (q11EdgeS003G022082P06AtanDown ^ 2)) = N3.frac (61500105451656887839305982904805974450464355685915205690729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61500105451656887839305982904805974450464355685915205690729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (61500105451656887839305982904805974450464355685915205690729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P06AtanP2 * (q11EdgeS003G022082P06AtanDown ^ 2)) = q11EdgeS003G022082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P06AtanDown ^ 2) 2 q11EdgeS003G022082P06AtanP2 q11EdgeS003G022082P06AtanP3 q11EdgeS003G022082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_58f856b0da07d850 : q11EdgeS003G022082P06AtanP4 = N3.frac (2427547932572564198139719234748278765293068702678651723965453031444344268286561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G022082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P06AtanP4_exact : (q11EdgeS003G022082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G022082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G022082P06AtanP4 = N3.frac (2427547932572564198139719234748278765293068702678651723965453031444344268286561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_58f856b0da07d850
  have hBridge2 : q11EdgeS003G022082P06AtanP3 = N3.frac (61500105451656887839305982904805974450464355685915205690729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a26d1a72771a6897
  have hBridge3 : q11EdgeS003G022082P06AtanDown = N3.frac (-6282694997) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6282694997 : Int) * (-6282694997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39472256425328830009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P06AtanDown ^ 2) = (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) := pow_two q11EdgeS003G022082P06AtanDown
  have hBridge10 : (q11EdgeS003G022082P06AtanDown ^ 2) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61500105451656887839305982904805974450464355685915205690729 : Int) * (39472256425328830009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2427547932572564198139719234748278765293068702678651723965453031444344268286561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P06AtanP3 * (q11EdgeS003G022082P06AtanDown ^ 2)) = N3.frac (2427547932572564198139719234748278765293068702678651723965453031444344268286561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2427547932572564198139719234748278765293068702678651723965453031444344268286561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2427547932572564198139719234748278765293068702678651723965453031444344268286561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P06AtanP3 * (q11EdgeS003G022082P06AtanDown ^ 2)) = q11EdgeS003G022082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P06AtanDown ^ 2) 3 q11EdgeS003G022082P06AtanP3 q11EdgeS003G022082P06AtanP4 q11EdgeS003G022082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ff834692d53b1460 : q11EdgeS003G022082P06AtanP5 = N3.frac (95820794479281114557261273289916191410250147726399653890772119268964170509805052182144193268209049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G022082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P06AtanP5_exact : (q11EdgeS003G022082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G022082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G022082P06AtanP5 = N3.frac (95820794479281114557261273289916191410250147726399653890772119268964170509805052182144193268209049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ff834692d53b1460
  have hBridge2 : q11EdgeS003G022082P06AtanP4 = N3.frac (2427547932572564198139719234748278765293068702678651723965453031444344268286561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_58f856b0da07d850
  have hBridge3 : q11EdgeS003G022082P06AtanDown = N3.frac (-6282694997) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6282694997 : Int) * (-6282694997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39472256425328830009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P06AtanDown ^ 2) = (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) := pow_two q11EdgeS003G022082P06AtanDown
  have hBridge10 : (q11EdgeS003G022082P06AtanDown ^ 2) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2427547932572564198139719234748278765293068702678651723965453031444344268286561 : Int) * (39472256425328830009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (95820794479281114557261273289916191410250147726399653890772119268964170509805052182144193268209049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P06AtanP4 * (q11EdgeS003G022082P06AtanDown ^ 2)) = N3.frac (95820794479281114557261273289916191410250147726399653890772119268964170509805052182144193268209049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95820794479281114557261273289916191410250147726399653890772119268964170509805052182144193268209049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (95820794479281114557261273289916191410250147726399653890772119268964170509805052182144193268209049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P06AtanP4 * (q11EdgeS003G022082P06AtanDown ^ 2)) = q11EdgeS003G022082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P06AtanDown ^ 2) 4 q11EdgeS003G022082P06AtanP4 q11EdgeS003G022082P06AtanP5 q11EdgeS003G022082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6303268818f2f592 : q11EdgeS003G022082P06AtanP6 = N3.frac (3782262970564917256175026484234969529616050805281256159176929360751736763496610558103518132904806327345072745996551441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G022082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P06AtanP6_exact : (q11EdgeS003G022082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G022082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G022082P06AtanP6 = N3.frac (3782262970564917256175026484234969529616050805281256159176929360751736763496610558103518132904806327345072745996551441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6303268818f2f592
  have hBridge2 : q11EdgeS003G022082P06AtanP5 = N3.frac (95820794479281114557261273289916191410250147726399653890772119268964170509805052182144193268209049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ff834692d53b1460
  have hBridge3 : q11EdgeS003G022082P06AtanDown = N3.frac (-6282694997) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6282694997 : Int) * (-6282694997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (39472256425328830009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P06AtanDown ^ 2) = (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanDown) := pow_two q11EdgeS003G022082P06AtanDown
  have hBridge10 : (q11EdgeS003G022082P06AtanDown ^ 2) = N3.frac (39472256425328830009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95820794479281114557261273289916191410250147726399653890772119268964170509805052182144193268209049 : Int) * (39472256425328830009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3782262970564917256175026484234969529616050805281256159176929360751736763496610558103518132904806327345072745996551441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P06AtanP5 * (q11EdgeS003G022082P06AtanDown ^ 2)) = N3.frac (3782262970564917256175026484234969529616050805281256159176929360751736763496610558103518132904806327345072745996551441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3782262970564917256175026484234969529616050805281256159176929360751736763496610558103518132904806327345072745996551441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3782262970564917256175026484234969529616050805281256159176929360751736763496610558103518132904806327345072745996551441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P06AtanP5 * (q11EdgeS003G022082P06AtanDown ^ 2)) = q11EdgeS003G022082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P06AtanDown ^ 2) 5 q11EdgeS003G022082P06AtanP5 q11EdgeS003G022082P06AtanP6 q11EdgeS003G022082P06AtanP5_exact hBridge19
def q11EdgeS003G022082P06AtanSeries : QI := ⟨((-215680873196424935326597383358634721570097683277525526721145553303445795288792326011760865882981724061902817770701483458777464170289100504697742564933288013 : Rat) / (45045 * 2 ^ 507)), ((-215680873179259510100891179856399519798433868450885311658017961700637833590222913142609058302995782805430432333063614089611949561973458481395425156861214643 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G022082P06AtanShifted : QI := ⟨((420374360867650512018288713838224942660609303634101524251090257777794713534717966963419417920132612508752153788119231635296699164895406470234126155306171766216677400564547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((420374360869287534538683360746508340303561107993480492608071234234398191411361317273380711748706065837800302150536059759861261716781610573069450098089153800680781002255549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G022082P06AtanPositive : QI := ⟨((2406941676540441094608407536209717057270832546050944136040339694314505269792825896179818256476377839372975677585529991803887421811017717479555522067269115748084467988484931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2406941676542078117137801809578735422597789729432149227676837189384634739700858092905544341983360018612956254006346499662269226226095202307403675070178404394492369412762813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G022082P06AtanValue : QI := ⟨((367579195131 : Rat) / 274877906944), ((735158390263 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5ed79a6a6633fe71 : q11EdgeS003G022082P06AtanSeries.lo = N3.frac (-215680873196424935326597383358634721570097683277525526721145553303445795288792326011760865882981724061902817770701483458777464170289100504697742564933288013) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3116ae615000334a : q11EdgeS003G022082P06AtanSeries.hi = N3.frac (-215680873179259510100891179856399519798433868450885311658017961700637833590222913142609058302995782805430432333063614089611949561973458481395425156861214643) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P06AtanSeries_exact : atser q11EdgeS003G022082P06AtanRatio = q11EdgeS003G022082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G022082P06AtanRatio q11EdgeS003G022082P06AtanDown q11EdgeS003G022082P06AtanUp q11EdgeS003G022082P06AtanH0 q11EdgeS003G022082P06AtanP6 q11EdgeS003G022082P06AtanSeries
    q11EdgeS003G022082P06AtanDown_exact q11EdgeS003G022082P06AtanUp_exact q11EdgeS003G022082P06AtanH0_exact q11EdgeS003G022082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P06AtanDown = N3.frac (-6282694997) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G022082P06AtanUp = N3.frac (-12565389993) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082P06AtanH0 = N3.frac (8737408530857949394667988652815870177791179387847325033420401589885232946693744003855043349216994570493014751274055707837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e87896ed5fbde8bb
  have hBridge7 : q11EdgeS003G022082P06AtanP6 = N3.frac (3782262970564917256175026484234969529616050805281256159176929360751736763496610558103518132904806327345072745996551441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6303268818f2f592
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-6282694997 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6282694996 rfl
  have hBridge11 : q11EdgeS003G022082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-6282694997 : Int) * (8737408530857949394667988652815870177791179387847325033420401589885232946693744003855043349216994570493014751274055707837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-54894472863566358779559750785099037528210143250757911587303214866502798838372353144218829563343735655412627601276709171526813591489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanH0) = N3.frac (-54894472863566358779559750785099037528210143250757911587303214866502798838372353144218829563343735655412627601276709171526813591489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G022082P06AtanDown) = N3.frac (6282694997) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6282694997) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (6282694997 : Int) * (3782262970564917256175026484234969529616050805281256159176929360751736763496610558103518132904806327345072745996551441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (23762804642506563909089806248845542436166205725238369249136329732617344723081127379854351181699807790064832833873585517623840677 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G022082P06AtanDown) * q11EdgeS003G022082P06AtanP6) = N3.frac (23762804642506563909089806248845542436166205725238369249136329732617344723081127379854351181699807790064832833873585517623840677) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (23762804642506563909089806248845542436166205725238369249136329732617344723081127379854351181699807790064832833873585517623840677 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (23762804642506563909089806248845542436166205725238369249136329732617344723081127379854351181699807790064832833873585517623840677 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G022082P06AtanDown) * q11EdgeS003G022082P06AtanP6) / (13 : Rat)) = N3.frac (23762804642506563909089806248845542436166205725238369249136329732617344723081127379854351181699807790064832833873585517623840677) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-54894472863566358779559750785099037528210143250757911587303214866502798838372353144218829563343735655412627601276709171526813591489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (23762804642506563909089806248845542436166205725238369249136329732617344723081127379854351181699807790064832833873585517623840677 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-215680873196424935326597383358634721570097683277525526721145553303445795288792326011760865882981724061902817770701483458777464170289100504697742564933288013 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanH0) - (((-q11EdgeS003G022082P06AtanDown) * q11EdgeS003G022082P06AtanP6) / (13 : Rat))) = N3.frac (-215680873196424935326597383358634721570097683277525526721145553303445795288792326011760865882981724061902817770701483458777464170289100504697742564933288013) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-54894472863566358779559750785099037528210143250757911587303214866502798838372353144218829563343735655412627601276709171526813591489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (23762804642506563909089806248845542436166205725238369249136329732617344723081127379854351181699807790064832833873585517623840677 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-215680873196424935326597218682398548999609793285168222221536470671640119386893429496995818844782793109690075380047794279109479020997561760750105431717396403 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanH0) + (((-q11EdgeS003G022082P06AtanDown) * q11EdgeS003G022082P06AtanP6) / (13 : Rat))) = N3.frac (-215680873196424935326597218682398548999609793285168222221536470671640119386893429496995818844782793109690075380047794279109479020997561760750105431717396403) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-12565389993 : Int) * 549755813888 - (-6282694997 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G022082P06AtanUp - q11EdgeS003G022082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-215680873196424935326597218682398548999609793285168222221536470671640119386893429496995818844782793109690075380047794279109479020997561760750105431717396403 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-215680873179259510100891179856399519798433868450885311658017961700637833590222913142609058302995782805430432333063614089611949561973458481395425156861214643 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanH0) + (((-q11EdgeS003G022082P06AtanDown) * q11EdgeS003G022082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G022082P06AtanUp - q11EdgeS003G022082P06AtanDown)) = N3.frac (-215680873179259510100891179856399519798433868450885311658017961700637833590222913142609058302995782805430432333063614089611949561973458481395425156861214643) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G022082P06AtanSeries.lo = N3.frac (-215680873196424935326597383358634721570097683277525526721145553303445795288792326011760865882981724061902817770701483458777464170289100504697742564933288013) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ed79a6a6633fe71
  have hBridge53 : q11EdgeS003G022082P06AtanSeries.hi = N3.frac (-215680873179259510100891179856399519798433868450885311658017961700637833590222913142609058302995782805430432333063614089611949561973458481395425156861214643) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3116ae615000334a
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-215680873196424935326597383358634721570097683277525526721145553303445795288792326011760865882981724061902817770701483458777464170289100504697742564933288013 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-215680873196424935326597383358634721570097683277525526721145553303445795288792326011760865882981724061902817770701483458777464170289100504697742564933288013 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanH0) - (((-q11EdgeS003G022082P06AtanDown) * q11EdgeS003G022082P06AtanP6) / (13 : Rat))) = q11EdgeS003G022082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-215680873179259510100891179856399519798433868450885311658017961700637833590222913142609058302995782805430432333063614089611949561973458481395425156861214643 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-215680873179259510100891179856399519798433868450885311658017961700637833590222913142609058302995782805430432333063614089611949561973458481395425156861214643 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G022082P06AtanDown * q11EdgeS003G022082P06AtanH0) + (((-q11EdgeS003G022082P06AtanDown) * q11EdgeS003G022082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G022082P06AtanUp - q11EdgeS003G022082P06AtanDown)) = q11EdgeS003G022082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f445872c5d6cb0cf : q11EdgeS003G022082P06AtanShifted.lo = N3.frac (420374360867650512018288713838224942660609303634101524251090257777794713534717966963419417920132612508752153788119231635296699164895406470234126155306171766216677400564547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3be2ec1a1c9a9be9 : q11EdgeS003G022082P06AtanShifted.hi = N3.frac (420374360869287534538683360746508340303561107993480492608071234234398191411361317273380711748706065837800302150536059759861261716781610573069450098089153800680781002255549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P06AtanShifted_exact : atanS q11EdgeS003G022082P06AtanReduced = q11EdgeS003G022082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G022082P06AtanReduced q11EdgeS003G022082P06AtanRatio q11EdgeS003G022082P06AtanIndex q11EdgeS003G022082P06AtanSeries q11EdgeS003G022082P06AtanShifted
    q11EdgeS003G022082P06AtanIndex_exact q11EdgeS003G022082P06AtanRatio_exact q11EdgeS003G022082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G022082P06AtanSeries.lo = N3.frac (-215680873196424935326597383358634721570097683277525526721145553303445795288792326011760865882981724061902817770701483458777464170289100504697742564933288013) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ed79a6a6633fe71
  have hBridge9 : q11EdgeS003G022082P06AtanSeries.hi = N3.frac (-215680873179259510100891179856399519798433868450885311658017961700637833590222913142609058302995782805430432333063614089611949561973458481395425156861214643) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3116ae615000334a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-215680873196424935326597383358634721570097683277525526721145553303445795288792326011760865882981724061902817770701483458777464170289100504697742564933288013 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (420374360867650512018288713838224942660609303634101524251090257777794713534717966963419417920132612508752153788119231635296699164895406470234126155306171766216677400564547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G022082P06AtanSeries.lo) = N3.frac (420374360867650512018288713838224942660609303634101524251090257777794713534717966963419417920132612508752153788119231635296699164895406470234126155306171766216677400564547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-215680873179259510100891179856399519798433868450885311658017961700637833590222913142609058302995782805430432333063614089611949561973458481395425156861214643 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (420374360869287534538683360746508340303561107993480492608071234234398191411361317273380711748706065837800302150536059759861261716781610573069450098089153800680781002255549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G022082P06AtanSeries.hi) = N3.frac (420374360869287534538683360746508340303561107993480492608071234234398191411361317273380711748706065837800302150536059759861261716781610573069450098089153800680781002255549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G022082P06AtanShifted.lo = N3.frac (420374360867650512018288713838224942660609303634101524251090257777794713534717966963419417920132612508752153788119231635296699164895406470234126155306171766216677400564547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f445872c5d6cb0cf
  have hBridge21 : q11EdgeS003G022082P06AtanShifted.hi = N3.frac (420374360869287534538683360746508340303561107993480492608071234234398191411361317273380711748706065837800302150536059759861261716781610573069450098089153800680781002255549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3be2ec1a1c9a9be9
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (420374360867650512018288713838224942660609303634101524251090257777794713534717966963419417920132612508752153788119231635296699164895406470234126155306171766216677400564547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (420374360867650512018288713838224942660609303634101524251090257777794713534717966963419417920132612508752153788119231635296699164895406470234126155306171766216677400564547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G022082P06AtanSeries.lo) = q11EdgeS003G022082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (420374360869287534538683360746508340303561107993480492608071234234398191411361317273380711748706065837800302150536059759861261716781610573069450098089153800680781002255549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (420374360869287534538683360746508340303561107993480492608071234234398191411361317273380711748706065837800302150536059759861261716781610573069450098089153800680781002255549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G022082P06AtanSeries.hi) = q11EdgeS003G022082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G022082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4ba72414b6a6e149 : q11EdgeS003G022082P06AtanPositive.lo = N3.frac (2406941676540441094608407536209717057270832546050944136040339694314505269792825896179818256476377839372975677585529991803887421811017717479555522067269115748084467988484931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_abe8f62fd0992330 : q11EdgeS003G022082P06AtanPositive.hi = N3.frac (2406941676542078117137801809578735422597789729432149227676837189384634739700858092905544341983360018612956254006346499662269226226095202307403675070178404394492369412762813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P06AtanPositive_exact : atanP q11EdgeS003G022082P06AtanMagnitude = q11EdgeS003G022082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G022082P06AtanMagnitude q11EdgeS003G022082P06AtanReduced q11EdgeS003G022082P06AtanShifted q11EdgeS003G022082P06AtanPositive
    q11EdgeS003G022082P06AtanReduced_exact q11EdgeS003G022082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P06AtanMagnitude = N3.frac (6913349455279444860729) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (1 : Int) * 1644631753450000000000 < (6913349455279444860729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5268717701829444860728 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G022082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G022082P06AtanShifted.lo = N3.frac (420374360867650512018288713838224942660609303634101524251090257777794713534717966963419417920132612508752153788119231635296699164895406470234126155306171766216677400564547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f445872c5d6cb0cf
  have hBridge24 : q11EdgeS003G022082P06AtanShifted.hi = N3.frac (420374360869287534538683360746508340303561107993480492608071234234398191411361317273380711748706065837800302150536059759861261716781610573069450098089153800680781002255549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3be2ec1a1c9a9be9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (420374360869287534538683360746508340303561107993480492608071234234398191411361317273380711748706065837800302150536059759861261716781610573069450098089153800680781002255549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2406941676540441094608407536209717057270832546050944136040339694314505269792825896179818256476377839372975677585529991803887421811017717479555522067269115748084467988484931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082P06AtanShifted.hi) = N3.frac (2406941676540441094608407536209717057270832546050944136040339694314505269792825896179818256476377839372975677585529991803887421811017717479555522067269115748084467988484931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (420374360867650512018288713838224942660609303634101524251090257777794713534717966963419417920132612508752153788119231635296699164895406470234126155306171766216677400564547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2406941676542078117137801809578735422597789729432149227676837189384634739700858092905544341983360018612956254006346499662269226226095202307403675070178404394492369412762813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082P06AtanShifted.lo) = N3.frac (2406941676542078117137801809578735422597789729432149227676837189384634739700858092905544341983360018612956254006346499662269226226095202307403675070178404394492369412762813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G022082P06AtanPositive.lo = N3.frac (2406941676540441094608407536209717057270832546050944136040339694314505269792825896179818256476377839372975677585529991803887421811017717479555522067269115748084467988484931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4ba72414b6a6e149
  have hBridge46 : q11EdgeS003G022082P06AtanPositive.hi = N3.frac (2406941676542078117137801809578735422597789729432149227676837189384634739700858092905544341983360018612956254006346499662269226226095202307403675070178404394492369412762813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_abe8f62fd0992330
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2406941676540441094608407536209717057270832546050944136040339694314505269792825896179818256476377839372975677585529991803887421811017717479555522067269115748084467988484931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2406941676540441094608407536209717057270832546050944136040339694314505269792825896179818256476377839372975677585529991803887421811017717479555522067269115748084467988484931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082P06AtanShifted.hi) = q11EdgeS003G022082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2406941676542078117137801809578735422597789729432149227676837189384634739700858092905544341983360018612956254006346499662269226226095202307403675070178404394492369412762813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2406941676542078117137801809578735422597789729432149227676837189384634739700858092905544341983360018612956254006346499662269226226095202307403675070178404394492369412762813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082P06AtanShifted.lo) = q11EdgeS003G022082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G022082P06AtanValue_exact : atanI q11EdgeS003G022082P06AtanArgument = q11EdgeS003G022082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G022082P06AtanArgument q11EdgeS003G022082P06AtanMagnitude q11EdgeS003G022082P06AtanPositive q11EdgeS003G022082P06AtanValue
    q11EdgeS003G022082P06AtanMagnitude_exact q11EdgeS003G022082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P06AtanArgument = N3.frac (6913349455279444860729) (1644631753450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1644631753450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1644631753449999999999 rfl
  have hInt7 : (0 : Int) * 1644631753450000000000 ≤ (6913349455279444860729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6913349455279444860729 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G022082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082P06AtanPositive.lo = N3.frac (2406941676540441094608407536209717057270832546050944136040339694314505269792825896179818256476377839372975677585529991803887421811017717479555522067269115748084467988484931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4ba72414b6a6e149
  have hBridge10 : q11EdgeS003G022082P06AtanPositive.hi = N3.frac (2406941676542078117137801809578735422597789729432149227676837189384634739700858092905544341983360018612956254006346499662269226226095202307403675070178404394492369412762813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_abe8f62fd0992330
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1470316780524 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2406941676540441094608407536209717057270832546050944136040339694314505269792825896179818256476377839372975677585529991803887421811017717479555522067269115748084467988484931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1587183430739496939180881416514468171940706962370401617810889712147194445456591630892179889623081389154811554128321263672024702702376042052007850843485351962030907857043456 rfl
  have hInt13 : (2406941676540441094608407536209717057270832546050944136040339694314505269792825896179818256476377839372975677585529991803887421811017717479555522067269115748084467988484931 : Int) * 1099511627776 < ((1470316780524 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 212741861407496597620194387850756483962596760334796788466879571005763890225153551294305722056854557608636818509934881330541109322885280336751713673890648037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G022082P06AtanPositive.lo) = N3.frac (1470316780524) 1099511627776 := root129_rdn_cert (1470316780524 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1470316780526 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2406941676542078117137801809578735422597789729432149227676837189384634739700858092905544341983360018612956254006346499662269226226095202307403675070178404394492369412762813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1587183444592785721641916000030574668562349069409807707437709162642725748694992139992232387517983561466085707871338576391367790912380563247142709608296742237953751030693887 rfl
  have hInt17 : (2406941676542078117137801809578735422597789729432149227676837189384634739700858092905544341983360018612956254006346499662269226226095202307403675070178404394492369412762813 : Int) * 1099511627776 ≤ (1470316780526 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 212741847554207815159159804334649987340954653295390698840060120510232586986753042194253224161952385297362664766917568611198021112880759141616854909079257762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G022082P06AtanPositive.hi) = N3.frac (1470316780526) 1099511627776 := root129_rup_cert (1470316780526 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G022082P06AtanValue.lo = N3.frac (367579195131) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G022082P06AtanValue.hi = N3.frac (735158390263) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1470316780524 : Int) * 274877906944 = (367579195131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G022082P06AtanPositive.lo) = q11EdgeS003G022082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1470316780526 : Int) * 549755813888 = (735158390263 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G022082P06AtanPositive.hi) = q11EdgeS003G022082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G022082P06 : EV := ⟨⟨((-8163563051 : Rat) / 17179869184), ((-522468035261 : Rat) / 1099511627776)⟩, ⟨((728139765575 : Rat) / 2199023255552), ((728139765577 : Rat) / 2199023255552)⟩, ⟨((367579195131 : Rat) / 274877906944), ((735158390263 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G022082P06AtU_exact : edge q11EdgeS003G022082P06U q11EdgeS003G022082Y = q11EdgeS003G022082P06 := by
  refine q11Edge082_exact q11EdgeS003G022082P06U q11EdgeS003G022082Y q11EdgeS003G022082P06LogArgument q11EdgeS003G022082P06AtanArgument q11EdgeS003G022082P06LogValue q11EdgeS003G022082P06AtanValue q11EdgeS003G022082P06
    q11EdgeS003G022082P06LogArgument_exact q11EdgeS003G022082P06AtanArgument_exact q11EdgeS003G022082P06LogValue_exact q11EdgeS003G022082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P06U = N3.frac (6913349455279444860729) (5103156446461967605000) := rfl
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
  have hInt18 : (0 : Int) * 5103156446461967605000 ≤ (6913349455279444860729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6913349455279444860729 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G022082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1020631289292393521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020631289292393520 rfl
  have hInt22 : (0 : Int) * 1020631289292393521 ≤ (328926350690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328926350690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G022082P06LogValue.lo = N3.frac (728139765575) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G022082P06LogValue.hi = N3.frac (728139765577) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (728139765575 : Int) * (2199023255552 : Int) = (728139765575 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P06LogValue.lo) = N3.frac (728139765575) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (728139765577 : Int) * (2199023255552 : Int) = (728139765577 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P06LogValue.hi) = N3.frac (728139765577) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G022082P06AtanValue.lo = N3.frac (367579195131) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G022082P06AtanValue.hi = N3.frac (735158390263) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((728139765575 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1470883489977 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1470883489977) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6913349455279444860729 : Int) * (-1470883489977 : Int) * (11221959702489971594898660392960000 : Int) = (-10168731574212021744540208232413233 : Int) * 5103156446461967605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10168731574212021744540208232413233) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2191789004392572577128644608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (328926350690000000 : Int) * (367579195131 : Int) * (2191789004392572577128644608 : Int) = (944581900343806613206171875 : Int) * 1020631289292393521 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G022082Y * q11EdgeS003G022082P06AtanValue.lo) = N3.frac (944581900343806613206171875) (2191789004392572577128644608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2191789004392572577128644608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11221959702489971594898660392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10168731574212021744540208232413233 : Int) * 2191789004392572577128644608 + (944581900343806613206171875 : Int) * 11221959702489971594898660392960000) * (11221959702489971594898660392960000 : Int) = (-5332472244451731884924608232413233 : Int) * 11221959702489971594898660392960000 * 2191789004392572577128644608 := rfl
  have hBridge57 : ((q11EdgeS003G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P06AtanValue.lo)) = N3.frac (-5332472244451731884924608232413233) (11221959702489971594898660392960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((728139765577 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1470883489975 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1470883489975) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (448878388099598863795946415718400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6913349455279444860729 : Int) * (-1470883489975 : Int) * (448878388099598863795946415718400 : Int) = (-406749262967927801825185973707671 : Int) * 5103156446461967605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P06LogValue.hi) - (1 : Rat))) = N3.frac (-406749262967927801825185973707671) (448878388099598863795946415718400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4383578008785145154257289216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (328926350690000000 : Int) * (735158390263 : Int) * (4383578008785145154257289216 : Int) = (1889163800690182963527109375 : Int) * 1020631289292393521 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G022082Y * q11EdgeS003G022082P06AtanValue.hi) = N3.frac (1889163800690182963527109375) (4383578008785145154257289216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (448878388099598863795946415718400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4383578008785145154257289216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (448878388099598863795946415718400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-406749262967927801825185973707671 : Int) * 4383578008785145154257289216 + (1889163800690182963527109375 : Int) * 448878388099598863795946415718400) * (448878388099598863795946415718400 : Int) = (-213298889777253066360009973707671 : Int) * 448878388099598863795946415718400 * 4383578008785145154257289216 := rfl
  have hBridge77 : ((q11EdgeS003G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P06AtanValue.hi)) = N3.frac (-213298889777253066360009973707671) (448878388099598863795946415718400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11221959702489971594898660392960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-522468035264 : Int) * 11221959702489971594898660392960000 ≤ (-5332472244451731884924608232413233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4253518394094908035621436828680192 rfl
  have hInt80 : (-5332472244451731884924608232413233 : Int) * 1099511627776 < ((-522468035264 : Int)+1) * 11221959702489971594898660392960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6968441308395063559277223564279807 rfl
  have hBridge81 : (rdn ((q11EdgeS003G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P06AtanValue.lo))) = N3.frac (-522468035264) 1099511627776 := root129_rdn_cert (-522468035264 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (448878388099598863795946415718400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-522468035261 : Int)-1) * 448878388099598863795946415718400 < (-213298889777253066360009973707671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169815286413753677307219074351103 rfl
  have hInt84 : (-213298889777253066360009973707671 : Int) * 1099511627776 ≤ (-522468035261 : Int) * 448878388099598863795946415718400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 279063101685845186488727341367296 rfl
  have hBridge85 : (rup ((q11EdgeS003G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P06AtanValue.hi))) = N3.frac (-522468035261) 1099511627776 := root129_rup_cert (-522468035261 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G022082P06.g.lo = N3.frac (-8163563051) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-522468035264 : Int) * 17179869184 = (-8163563051 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P06AtanValue.lo))) = q11EdgeS003G022082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G022082P06.g.hi = N3.frac (-522468035261) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-522468035261 : Int) * 1099511627776 = (-522468035261 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G022082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P06AtanValue.hi))) = q11EdgeS003G022082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G022082P06.l.lo = N3.frac (728139765575) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (728139765575 : Int) * 2199023255552 = (728139765575 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P06LogValue.lo) = q11EdgeS003G022082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G022082P06.l.hi = N3.frac (728139765577) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (728139765577 : Int) * 2199023255552 = (728139765577 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P06LogValue.hi) = q11EdgeS003G022082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G022082P06.a.lo = N3.frac (367579195131) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (367579195131 : Int) * 274877906944 = (367579195131 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G022082P06AtanValue.lo = q11EdgeS003G022082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G022082P06.a.hi = N3.frac (735158390263) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (735158390263 : Int) * 549755813888 = (735158390263 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G022082P06AtanValue.hi = q11EdgeS003G022082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G022082P06_exact : edge (q11EdgeS003G022082X - pinnedEdge 6) q11EdgeS003G022082Y = q11EdgeS003G022082P06 := by
  rw [q11EdgeS003G022082P06U_exact]
  exact q11EdgeS003G022082P06AtU_exact

end Li2Lean.P0.Q11Data
end
