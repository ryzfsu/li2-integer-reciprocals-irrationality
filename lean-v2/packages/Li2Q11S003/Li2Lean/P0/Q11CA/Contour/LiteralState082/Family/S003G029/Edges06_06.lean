/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G029.Coordinates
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
def q11EdgeS003G029082P06U : Rat := ((6839377630426733527929 : Rat) / 5167468587700631605000)
def q11EdgeS003G029082P06LogArgument : Rat := ((51168196475386011388861767160398730623029041 : Rat) / 26702731604872760189284668915924876025000000)
def q11EdgeS003G029082P06AtanArgument : Rat := ((6839377630426733527929 : Rat) / 2095497579050000000000)
theorem q11EdgeS003G029082P06U_exact : q11EdgeS003G029082X - pinnedEdge 6 = q11EdgeS003G029082P06U := by
  have hBridge1 : q11EdgeS003G029082X = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12006846218127365132929 : Int) * 32 - (32 : Int) * 5167468587700631605000) * (5167468587700631605000 : Int) = (6839377630426733527929 : Int) * 5167468587700631605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G029082X - pinnedEdge 6) = N3.frac (6839377630426733527929) (5167468587700631605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G029082P06U = N3.frac (6839377630426733527929) (5167468587700631605000) := rfl
  have hInt9 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6839377630426733527929 : Int) * 5167468587700631605000 = (6839377630426733527929 : Int) * 5167468587700631605000 := rfl
  have hBridge12 : (q11EdgeS003G029082X - pinnedEdge 6) = q11EdgeS003G029082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G029082P06LogArgument_exact : q11EdgeS003G029082P06U ^ 2 + q11EdgeS003G029082Y ^ 2 = q11EdgeS003G029082P06LogArgument := by
  have hBridge1 : q11EdgeS003G029082P06U = N3.frac (6839377630426733527929) (5167468587700631605000) := rfl
  have hInt2 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6839377630426733527929 : Int) * (6839377630426733527929 : Int) * (26702731604872760189284668915924876025000000 : Int) = (46777086371581600389959267160398730623029041 : Int) * 5167468587700631605000 * 5167468587700631605000 := rfl
  have hBridge6 : (q11EdgeS003G029082P06U * q11EdgeS003G029082P06U) = N3.frac (46777086371581600389959267160398730623029041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P06U ^ 2) = (q11EdgeS003G029082P06U * q11EdgeS003G029082P06U) := pow_two q11EdgeS003G029082P06U
  have hBridge8 : (q11EdgeS003G029082P06U ^ 2) = N3.frac (46777086371581600389959267160398730623029041) (26702731604872760189284668915924876025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt10 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1068109264194910407571386756636995041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (419099515810000000 : Int) * (419099515810000000 : Int) * (1068109264194910407571386756636995041 : Int) = (175644404152176439956100000000000000 : Int) * 1033493717540126321 * 1033493717540126321 := rfl
  have hBridge14 : (q11EdgeS003G029082Y * q11EdgeS003G029082Y) = N3.frac (175644404152176439956100000000000000) (1068109264194910407571386756636995041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G029082Y ^ 2) = (q11EdgeS003G029082Y * q11EdgeS003G029082Y) := pow_two q11EdgeS003G029082Y
  have hBridge16 : (q11EdgeS003G029082Y ^ 2) = N3.frac (175644404152176439956100000000000000) (1068109264194910407571386756636995041) := hBridge15.trans hBridge14
  have hInt17 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1068109264194910407571386756636995041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((46777086371581600389959267160398730623029041 : Int) * 1068109264194910407571386756636995041 + (175644404152176439956100000000000000 : Int) * 26702731604872760189284668915924876025000000) * (26702731604872760189284668915924876025000000 : Int) = (51168196475386011388861767160398730623029041 : Int) * 26702731604872760189284668915924876025000000 * 1068109264194910407571386756636995041 := rfl
  have hBridge21 : ((q11EdgeS003G029082P06U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = N3.frac (51168196475386011388861767160398730623029041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G029082P06LogArgument = N3.frac (51168196475386011388861767160398730623029041) (26702731604872760189284668915924876025000000) := rfl
  have hInt23 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51168196475386011388861767160398730623029041 : Int) * 26702731604872760189284668915924876025000000 = (51168196475386011388861767160398730623029041 : Int) * 26702731604872760189284668915924876025000000 := rfl
  have hBridge26 : ((q11EdgeS003G029082P06U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = q11EdgeS003G029082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G029082P06AtanArgument_exact : q11EdgeS003G029082P06U / q11EdgeS003G029082Y = q11EdgeS003G029082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G029082P06U = N3.frac (6839377630426733527929) (5167468587700631605000) := rfl
  have hBridge2 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (419099515810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6839377630426733527929 : Int) * 1033493717540126321 * (2095497579050000000000 : Int) = (6839377630426733527929 : Int) * 5167468587700631605000 * (419099515810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G029082P06U / q11EdgeS003G029082Y) = N3.frac (6839377630426733527929) (2095497579050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G029082P06AtanArgument = N3.frac (6839377630426733527929) (2095497579050000000000) := rfl
  have hInt10 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6839377630426733527929 : Int) * 2095497579050000000000 = (6839377630426733527929 : Int) * 2095497579050000000000 := rfl
  have hBridge13 : (q11EdgeS003G029082P06U / q11EdgeS003G029082Y) = q11EdgeS003G029082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G029082P06LogK : Int := 1
def q11EdgeS003G029082P06LogDown : Rat := ((263362695573 : Rat) / 274877906944)
def q11EdgeS003G029082P06LogUp : Rat := ((1053450782293 : Rat) / 1099511627776)
def q11EdgeS003G029082P06LogY : Rat := ((-11515211371 : Rat) / 538240602517)
theorem q11EdgeS003G029082P06LogK_exact : logRed q11EdgeS003G029082P06LogArgument = q11EdgeS003G029082P06LogK := by
  have hBridge1 : q11EdgeS003G029082P06LogArgument = N3.frac (51168196475386011388861767160398730623029041) (26702731604872760189284668915924876025000000) := rfl
  have hInt2 : (26702731604872760189284668915924876025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8597668360787089818880355433442464456188561 : Int) * 51168196475386011388861767160398730623029041 + (-16474988043346289319116092489120869049060147 : Int) * 26702731604872760189284668915924876025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G029082P06LogArgument.num = (51168196475386011388861767160398730623029041 : Int) ∧ q11EdgeS003G029082P06LogArgument.den = (26702731604872760189284668915924876025000000 : Nat) := N3.canonical hInt2 (8597668360787089818880355433442464456188561) (-16474988043346289319116092489120869049060147) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 51168196475386011388861767160398730623029041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (51168196475386011388861767160398730623029041 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 51168196475386011388861767160398730623029041 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26702731604872760189284668915924876025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26702731604872760189284668915924876025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26702731604872760189284668915924876025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (53405463209745520378569337831849752050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51168196475386011388861767160398730623029041 : Int) * 1 * (53405463209745520378569337831849752050000000 : Int) = (51168196475386011388861767160398730623029041 : Int) * 26702731604872760189284668915924876025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G029082P06LogArgument / pow2z (1 : Int)) = N3.frac (51168196475386011388861767160398730623029041) (53405463209745520378569337831849752050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (53405463209745520378569337831849752050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53405463209745520378569337831849752049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (51168196475386011388861767160398730623029041 : Int) * 3 ≤ (4 : Int) * 53405463209745520378569337831849752050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60117263412824047347692049846202816330912877 rfl
  have hBridge42 : (q11EdgeS003G029082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (53405463209745520378569337831849752050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53405463209745520378569337831849752049999999 rfl
  have hInt45 : (2 : Int) * 53405463209745520378569337831849752050000000 ≤ (51168196475386011388861767160398730623029041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46693663006666993409446625817496687769087123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G029082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G029082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G029082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 51168196475386011388861767160398730623029041 : Int) - (Nat.log2 26702731604872760189284668915924876025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G029082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G029082P06LogDown_exact : rdn (q11EdgeS003G029082P06LogArgument / pow2z q11EdgeS003G029082P06LogK) = q11EdgeS003G029082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G029082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G029082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P06LogArgument = N3.frac (51168196475386011388861767160398730623029041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53405463209745520378569337831849752050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51168196475386011388861767160398730623029041 : Int) * 1 * (53405463209745520378569337831849752050000000 : Int) = (51168196475386011388861767160398730623029041 : Int) * 26702731604872760189284668915924876025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P06LogArgument / pow2z q11EdgeS003G029082P06LogK) = N3.frac (51168196475386011388861767160398730623029041) (53405463209745520378569337831849752050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (53405463209745520378569337831849752050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1053450782292 : Int) * 53405463209745520378569337831849752050000000 ≤ (51168196475386011388861767160398730623029041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40815579060979195655357142052068803030242816 rfl
  have hInt18 : (51168196475386011388861767160398730623029041 : Int) * 1099511627776 < ((1053450782292 : Int)+1) * 53405463209745520378569337831849752050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12589884148766324723212195779780949019757183 rfl
  have hBridge19 : (rdn (q11EdgeS003G029082P06LogArgument / pow2z q11EdgeS003G029082P06LogK)) = N3.frac (1053450782292) 1099511627776 := root129_rdn_cert (1053450782292 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082P06LogDown = N3.frac (263362695573) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1053450782292 : Int) * 274877906944 = (263362695573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G029082P06LogArgument / pow2z q11EdgeS003G029082P06LogK)) = q11EdgeS003G029082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082P06LogUp_exact : rup (q11EdgeS003G029082P06LogArgument / pow2z q11EdgeS003G029082P06LogK) = q11EdgeS003G029082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G029082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G029082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P06LogArgument = N3.frac (51168196475386011388861767160398730623029041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53405463209745520378569337831849752050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51168196475386011388861767160398730623029041 : Int) * 1 * (53405463209745520378569337831849752050000000 : Int) = (51168196475386011388861767160398730623029041 : Int) * 26702731604872760189284668915924876025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P06LogArgument / pow2z q11EdgeS003G029082P06LogK) = N3.frac (51168196475386011388861767160398730623029041) (53405463209745520378569337831849752050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (53405463209745520378569337831849752050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1053450782293 : Int)-1) * 53405463209745520378569337831849752050000000 < (51168196475386011388861767160398730623029041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40815579060979195655357142052068803030242815 rfl
  have hInt18 : (51168196475386011388861767160398730623029041 : Int) * 1099511627776 ≤ (1053450782293 : Int) * 53405463209745520378569337831849752050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12589884148766324723212195779780949019757184 rfl
  have hBridge19 : (rup (q11EdgeS003G029082P06LogArgument / pow2z q11EdgeS003G029082P06LogK)) = N3.frac (1053450782293) 1099511627776 := root129_rup_cert (1053450782293 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082P06LogUp = N3.frac (1053450782293) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1053450782293 : Int) * 1099511627776 = (1053450782293 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G029082P06LogArgument / pow2z q11EdgeS003G029082P06LogK)) = q11EdgeS003G029082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082P06LogY_exact : logCoordinate q11EdgeS003G029082P06LogDown = q11EdgeS003G029082P06LogY := by
  have hBridge1 : q11EdgeS003G029082P06LogDown = N3.frac (263362695573) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((263362695573 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-11515211371 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G029082P06LogDown - (1 : Rat)) = N3.frac (-11515211371) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((263362695573 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (538240602517 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G029082P06LogDown + (1 : Rat)) = N3.frac (538240602517) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-11515211371 : Int) * 274877906944 * (538240602517 : Int) = (-11515211371 : Int) * 274877906944 * (538240602517 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G029082P06LogDown - (1 : Rat)) / (q11EdgeS003G029082P06LogDown + (1 : Rat))) = N3.frac (-11515211371) (538240602517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G029082P06LogDown = ((q11EdgeS003G029082P06LogDown - (1 : Rat)) / (q11EdgeS003G029082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G029082P06LogDown = N3.frac (-11515211371) (538240602517) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G029082P06LogY = N3.frac (-11515211371) (538240602517) := rfl
  have hInt23 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-11515211371 : Int) * 538240602517 = (-11515211371 : Int) * 538240602517 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G029082P06LogDown = q11EdgeS003G029082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G029082P06LogH0 : Rat := ((7071866797050573382465475156208480875602659244769144768827038028348041182185753467931885208066177641470542037926899626892 : Rat) / 7070787709327685040143893741127152217168989153484667468915925817369801750140140277138019744993126513430522931994578930785)
def q11EdgeS003G029082P06LogH1 : Rat := ((8137910759603147610687208837609091963552453425589254981095769104985443695950360628705952907373827 : Rat) / 24407027274408292847993178418799403541622392433175265889182874593004474197298756580784057149433065)
def q11EdgeS003G029082P06LogH2 : Rat := ((16855202872433184369736246533380881186889370350896854488470436331256362592 : Rat) / 84248460689587271019358973097490125372460891901183153181403208753966001585)
def q11EdgeS003G029082P06LogH3 : Rat := ((8311810941345932716407403103441089740594464264255 : Rat) / 58161963345755354484726464390367468503335434070053)
def q11EdgeS003G029082P06LogH4 : Rat := ((3187925809012764323384948 : Rat) / 28680591673588455486793611)
def q11EdgeS003G029082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082P06LogP1 : Rat := ((132600092918807699641 : Rat) / 289702946197863186735289)
def q11EdgeS003G029082P06LogP2 : Rat := ((17582784642076435849617522863586071528881 : Rat) / 83927797035722012243472531587831844882157913521)
def q11EdgeS003G029082P06LogP3 : Rat := ((2331478877310720374960735257202798126624442682511235504831721 : Rat) / 24314130069144955561142560778496428678920892323573781581934547980942569)
def q11EdgeS003G029082P06LogP4 : Rat := ((309154315769638978329512247598996831616336172102025036416156244449570912817112161 : Rat) / 7043875115269348585279416571082078944191166647381029116647294254835346088686509835724114617441)
def q11EdgeS003G029082P06LogP5 : Rat := ((40993890997304545039668650494742356098004589400309611380686771567705366130020976357914199589096434201 : Rat) / 2040631373543343445928973662662958792833763103458778490307626498519423304513748997731030229435245747021795939969575449)
def q11EdgeS003G029082P06LogP6 : Rat := ((5435793755346057110845495064530711788829210342279344834722518658932202296616676165765495592112541381231988625936527821841 : Rat) / 591176921019298881496711222154906284978796245720697562047098213228380445993569940530813572730425008197205200589920124150727010310809676319761)
theorem q11EdgeS003G029082P06LogH6_exact : hsum (q11EdgeS003G029082P06LogY ^ 2) 6 0 = q11EdgeS003G029082P06LogH6 := by
  have hBridge1 : q11EdgeS003G029082P06LogY = N3.frac (-11515211371) (538240602517) := rfl
  have hInt2 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11515211371 : Int) * (-11515211371 : Int) * (289702946197863186735289 : Int) = (132600092918807699641 : Int) * 538240602517 * 538240602517 := rfl
  have hBridge6 : (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) = N3.frac (132600092918807699641) (289702946197863186735289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P06LogY ^ 2) = (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) := pow_two q11EdgeS003G029082P06LogY
  have hBridge8 : (q11EdgeS003G029082P06LogY ^ 2) = N3.frac (132600092918807699641) (289702946197863186735289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G029082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G029082P06LogH5_exact : hsum (q11EdgeS003G029082P06LogY ^ 2) 5 1 = q11EdgeS003G029082P06LogH5 := by
  have hBridge1 : q11EdgeS003G029082P06LogY = N3.frac (-11515211371) (538240602517) := rfl
  have hInt2 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11515211371 : Int) * (-11515211371 : Int) * (289702946197863186735289 : Int) = (132600092918807699641 : Int) * 538240602517 * 538240602517 := rfl
  have hBridge6 : (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) = N3.frac (132600092918807699641) (289702946197863186735289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P06LogY ^ 2) = (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) := pow_two q11EdgeS003G029082P06LogY
  have hBridge8 : (q11EdgeS003G029082P06LogY ^ 2) = N3.frac (132600092918807699641) (289702946197863186735289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132600092918807699641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 289702946197863186735289 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G029082P06LogY ^ 2) * q11EdgeS003G029082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082P06LogY ^ 2) * q11EdgeS003G029082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082P06LogY ^ 2) * q11EdgeS003G029082P06LogH6)) = q11EdgeS003G029082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P06LogY ^ 2) 5 0 q11EdgeS003G029082P06LogH6 q11EdgeS003G029082P06LogH5 q11EdgeS003G029082P06LogH6_exact hBridge32
theorem q11EdgeS003G029082P06LogH4_exact : hsum (q11EdgeS003G029082P06LogY ^ 2) 4 2 = q11EdgeS003G029082P06LogH4 := by
  have hBridge1 : q11EdgeS003G029082P06LogY = N3.frac (-11515211371) (538240602517) := rfl
  have hInt2 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11515211371 : Int) * (-11515211371 : Int) * (289702946197863186735289 : Int) = (132600092918807699641 : Int) * 538240602517 * 538240602517 := rfl
  have hBridge6 : (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) = N3.frac (132600092918807699641) (289702946197863186735289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P06LogY ^ 2) = (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) := pow_two q11EdgeS003G029082P06LogY
  have hBridge8 : (q11EdgeS003G029082P06LogY ^ 2) = N3.frac (132600092918807699641) (289702946197863186735289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P06LogH4 = N3.frac (3187925809012764323384948) (28680591673588455486793611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3186732408176495054088179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132600092918807699641 : Int) * (1 : Int) * (3186732408176495054088179 : Int) = (132600092918807699641 : Int) * 289702946197863186735289 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G029082P06LogY ^ 2) * q11EdgeS003G029082P06LogH5) = N3.frac (132600092918807699641) (3186732408176495054088179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3186732408176495054088179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28680591673588455486793611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3186732408176495054088179 + (132600092918807699641 : Int) * 9) * (28680591673588455486793611 : Int) = (3187925809012764323384948 : Int) * 9 * 3186732408176495054088179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082P06LogY ^ 2) * q11EdgeS003G029082P06LogH5)) = N3.frac (3187925809012764323384948) (28680591673588455486793611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28680591673588455486793611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28680591673588455486793611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3187925809012764323384948 : Int) * 28680591673588455486793611 = (3187925809012764323384948 : Int) * 28680591673588455486793611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082P06LogY ^ 2) * q11EdgeS003G029082P06LogH5)) = q11EdgeS003G029082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P06LogY ^ 2) 4 1 q11EdgeS003G029082P06LogH5 q11EdgeS003G029082P06LogH4 q11EdgeS003G029082P06LogH5_exact hBridge32
theorem q11EdgeS003G029082P06LogH3_exact : hsum (q11EdgeS003G029082P06LogY ^ 2) 3 3 = q11EdgeS003G029082P06LogH3 := by
  have hBridge1 : q11EdgeS003G029082P06LogY = N3.frac (-11515211371) (538240602517) := rfl
  have hInt2 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11515211371 : Int) * (-11515211371 : Int) * (289702946197863186735289 : Int) = (132600092918807699641 : Int) * 538240602517 * 538240602517 := rfl
  have hBridge6 : (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) = N3.frac (132600092918807699641) (289702946197863186735289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P06LogY ^ 2) = (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) := pow_two q11EdgeS003G029082P06LogY
  have hBridge8 : (q11EdgeS003G029082P06LogY ^ 2) = N3.frac (132600092918807699641) (289702946197863186735289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P06LogH3 = N3.frac (8311810941345932716407403103441089740594464264255) (58161963345755354484726464390367468503335434070053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P06LogH4 = N3.frac (3187925809012764323384948) (28680591673588455486793611) := rfl
  have hInt19 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28680591673588455486793611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8308851906536479212103780627195352643333633438579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132600092918807699641 : Int) * (3187925809012764323384948 : Int) * (8308851906536479212103780627195352643333633438579 : Int) = (422719258493357757660353749391013894404403668 : Int) * 289702946197863186735289 * 28680591673588455486793611 := rfl
  have hBridge23 : ((q11EdgeS003G029082P06LogY ^ 2) * q11EdgeS003G029082P06LogH4) = N3.frac (422719258493357757660353749391013894404403668) (8308851906536479212103780627195352643333633438579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8308851906536479212103780627195352643333633438579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58161963345755354484726464390367468503335434070053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8308851906536479212103780627195352643333633438579 + (422719258493357757660353749391013894404403668 : Int) * 7) * (58161963345755354484726464390367468503335434070053 : Int) = (8311810941345932716407403103441089740594464264255 : Int) * 7 * 8308851906536479212103780627195352643333633438579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082P06LogY ^ 2) * q11EdgeS003G029082P06LogH4)) = N3.frac (8311810941345932716407403103441089740594464264255) (58161963345755354484726464390367468503335434070053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58161963345755354484726464390367468503335434070053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58161963345755354484726464390367468503335434070053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8311810941345932716407403103441089740594464264255 : Int) * 58161963345755354484726464390367468503335434070053 = (8311810941345932716407403103441089740594464264255 : Int) * 58161963345755354484726464390367468503335434070053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082P06LogY ^ 2) * q11EdgeS003G029082P06LogH4)) = q11EdgeS003G029082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P06LogY ^ 2) 3 2 q11EdgeS003G029082P06LogH4 q11EdgeS003G029082P06LogH3 q11EdgeS003G029082P06LogH4_exact hBridge32
theorem q11EdgeS003G029082P06LogH2_exact : hsum (q11EdgeS003G029082P06LogY ^ 2) 2 4 = q11EdgeS003G029082P06LogH2 := by
  have hBridge1 : q11EdgeS003G029082P06LogY = N3.frac (-11515211371) (538240602517) := rfl
  have hInt2 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11515211371 : Int) * (-11515211371 : Int) * (289702946197863186735289 : Int) = (132600092918807699641 : Int) * 538240602517 * 538240602517 := rfl
  have hBridge6 : (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) = N3.frac (132600092918807699641) (289702946197863186735289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P06LogY ^ 2) = (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) := pow_two q11EdgeS003G029082P06LogY
  have hBridge8 : (q11EdgeS003G029082P06LogY ^ 2) = N3.frac (132600092918807699641) (289702946197863186735289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P06LogH2 = N3.frac (16855202872433184369736246533380881186889370350896854488470436331256362592) (84248460689587271019358973097490125372460891901183153181403208753966001585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P06LogH3 = N3.frac (8311810941345932716407403103441089740594464264255) (58161963345755354484726464390367468503335434070053) := rfl
  have hInt19 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58161963345755354484726464390367468503335434070053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16849692137917454203871794619498025074492178380236630636280641750793200317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132600092918807699641 : Int) * (8311810941345932716407403103441089740594464264255 : Int) * (16849692137917454203871794619498025074492178380236630636280641750793200317 : Int) = (1102146903146033172890382776571222479438394132044770437958916092632455 : Int) * 289702946197863186735289 * 58161963345755354484726464390367468503335434070053 := rfl
  have hBridge23 : ((q11EdgeS003G029082P06LogY ^ 2) * q11EdgeS003G029082P06LogH3) = N3.frac (1102146903146033172890382776571222479438394132044770437958916092632455) (16849692137917454203871794619498025074492178380236630636280641750793200317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16849692137917454203871794619498025074492178380236630636280641750793200317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84248460689587271019358973097490125372460891901183153181403208753966001585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16849692137917454203871794619498025074492178380236630636280641750793200317 + (1102146903146033172890382776571222479438394132044770437958916092632455 : Int) * 5) * (84248460689587271019358973097490125372460891901183153181403208753966001585 : Int) = (16855202872433184369736246533380881186889370350896854488470436331256362592 : Int) * 5 * 16849692137917454203871794619498025074492178380236630636280641750793200317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082P06LogY ^ 2) * q11EdgeS003G029082P06LogH3)) = N3.frac (16855202872433184369736246533380881186889370350896854488470436331256362592) (84248460689587271019358973097490125372460891901183153181403208753966001585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84248460689587271019358973097490125372460891901183153181403208753966001585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84248460689587271019358973097490125372460891901183153181403208753966001585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16855202872433184369736246533380881186889370350896854488470436331256362592 : Int) * 84248460689587271019358973097490125372460891901183153181403208753966001585 = (16855202872433184369736246533380881186889370350896854488470436331256362592 : Int) * 84248460689587271019358973097490125372460891901183153181403208753966001585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082P06LogY ^ 2) * q11EdgeS003G029082P06LogH3)) = q11EdgeS003G029082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P06LogY ^ 2) 2 3 q11EdgeS003G029082P06LogH3 q11EdgeS003G029082P06LogH2 q11EdgeS003G029082P06LogH3_exact hBridge32
theorem q11EdgeS003G029082P06LogH1_exact : hsum (q11EdgeS003G029082P06LogY ^ 2) 1 5 = q11EdgeS003G029082P06LogH1 := by
  have hBridge1 : q11EdgeS003G029082P06LogY = N3.frac (-11515211371) (538240602517) := rfl
  have hInt2 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11515211371 : Int) * (-11515211371 : Int) * (289702946197863186735289 : Int) = (132600092918807699641 : Int) * 538240602517 * 538240602517 := rfl
  have hBridge6 : (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) = N3.frac (132600092918807699641) (289702946197863186735289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P06LogY ^ 2) = (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) := pow_two q11EdgeS003G029082P06LogY
  have hBridge8 : (q11EdgeS003G029082P06LogY ^ 2) = N3.frac (132600092918807699641) (289702946197863186735289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P06LogH1 = N3.frac (8137910759603147610687208837609091963552453425589254981095769104985443695950360628705952907373827) (24407027274408292847993178418799403541622392433175265889182874593004474197298756580784057149433065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P06LogH2 = N3.frac (16855202872433184369736246533380881186889370350896854488470436331256362592) (84248460689587271019358973097490125372460891901183153181403208753966001585) := rfl
  have hInt19 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84248460689587271019358973097490125372460891901183153181403208753966001585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24407027274408292847993178418799403541622392433175265889182874593004474197298756580784057149433065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132600092918807699641 : Int) * (16855202872433184369736246533380881186889370350896854488470436331256362592 : Int) * (24407027274408292847993178418799403541622392433175265889182874593004474197298756580784057149433065 : Int) = (2235001467049994689482698009290783011655947864166351368144240650618963517441768444600524229472 : Int) * 289702946197863186735289 * 84248460689587271019358973097490125372460891901183153181403208753966001585 := rfl
  have hBridge23 : ((q11EdgeS003G029082P06LogY ^ 2) * q11EdgeS003G029082P06LogH2) = N3.frac (2235001467049994689482698009290783011655947864166351368144240650618963517441768444600524229472) (24407027274408292847993178418799403541622392433175265889182874593004474197298756580784057149433065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24407027274408292847993178418799403541622392433175265889182874593004474197298756580784057149433065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24407027274408292847993178418799403541622392433175265889182874593004474197298756580784057149433065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24407027274408292847993178418799403541622392433175265889182874593004474197298756580784057149433065 + (2235001467049994689482698009290783011655947864166351368144240650618963517441768444600524229472 : Int) * 3) * (24407027274408292847993178418799403541622392433175265889182874593004474197298756580784057149433065 : Int) = (8137910759603147610687208837609091963552453425589254981095769104985443695950360628705952907373827 : Int) * 3 * 24407027274408292847993178418799403541622392433175265889182874593004474197298756580784057149433065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082P06LogY ^ 2) * q11EdgeS003G029082P06LogH2)) = N3.frac (8137910759603147610687208837609091963552453425589254981095769104985443695950360628705952907373827) (24407027274408292847993178418799403541622392433175265889182874593004474197298756580784057149433065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24407027274408292847993178418799403541622392433175265889182874593004474197298756580784057149433065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24407027274408292847993178418799403541622392433175265889182874593004474197298756580784057149433065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8137910759603147610687208837609091963552453425589254981095769104985443695950360628705952907373827 : Int) * 24407027274408292847993178418799403541622392433175265889182874593004474197298756580784057149433065 = (8137910759603147610687208837609091963552453425589254981095769104985443695950360628705952907373827 : Int) * 24407027274408292847993178418799403541622392433175265889182874593004474197298756580784057149433065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082P06LogY ^ 2) * q11EdgeS003G029082P06LogH2)) = q11EdgeS003G029082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P06LogY ^ 2) 1 4 q11EdgeS003G029082P06LogH2 q11EdgeS003G029082P06LogH1 q11EdgeS003G029082P06LogH2_exact hBridge32
theorem q11EdgeS003G029082P06LogH0_exact : hsum (q11EdgeS003G029082P06LogY ^ 2) 0 6 = q11EdgeS003G029082P06LogH0 := by
  have hBridge1 : q11EdgeS003G029082P06LogY = N3.frac (-11515211371) (538240602517) := rfl
  have hInt2 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11515211371 : Int) * (-11515211371 : Int) * (289702946197863186735289 : Int) = (132600092918807699641 : Int) * 538240602517 * 538240602517 := rfl
  have hBridge6 : (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) = N3.frac (132600092918807699641) (289702946197863186735289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P06LogY ^ 2) = (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) := pow_two q11EdgeS003G029082P06LogY
  have hBridge8 : (q11EdgeS003G029082P06LogY ^ 2) = N3.frac (132600092918807699641) (289702946197863186735289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P06LogH0 = N3.frac (7071866797050573382465475156208480875602659244769144768827038028348041182185753467931885208066177641470542037926899626892) (7070787709327685040143893741127152217168989153484667468915925817369801750140140277138019744993126513430522931994578930785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P06LogH1 = N3.frac (8137910759603147610687208837609091963552453425589254981095769104985443695950360628705952907373827) (24407027274408292847993178418799403541622392433175265889182874593004474197298756580784057149433065) := rfl
  have hInt19 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24407027274408292847993178418799403541622392433175265889182874593004474197298756580784057149433065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7070787709327685040143893741127152217168989153484667468915925817369801750140140277138019744993126513430522931994578930785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132600092918807699641 : Int) * (8137910759603147610687208837609091963552453425589254981095769104985443695950360628705952907373827 : Int) * (7070787709327685040143893741127152217168989153484667468915925817369801750140140277138019744993126513430522931994578930785 : Int) = (1079087722888342321581415081328658433670091284477299911112210978239432045613190793865463073051128040019105932320696107 : Int) * 289702946197863186735289 * 24407027274408292847993178418799403541622392433175265889182874593004474197298756580784057149433065 := rfl
  have hBridge23 : ((q11EdgeS003G029082P06LogY ^ 2) * q11EdgeS003G029082P06LogH1) = N3.frac (1079087722888342321581415081328658433670091284477299911112210978239432045613190793865463073051128040019105932320696107) (7070787709327685040143893741127152217168989153484667468915925817369801750140140277138019744993126513430522931994578930785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7070787709327685040143893741127152217168989153484667468915925817369801750140140277138019744993126513430522931994578930785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7070787709327685040143893741127152217168989153484667468915925817369801750140140277138019744993126513430522931994578930785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7070787709327685040143893741127152217168989153484667468915925817369801750140140277138019744993126513430522931994578930785 + (1079087722888342321581415081328658433670091284477299911112210978239432045613190793865463073051128040019105932320696107 : Int) * 1) * (7070787709327685040143893741127152217168989153484667468915925817369801750140140277138019744993126513430522931994578930785 : Int) = (7071866797050573382465475156208480875602659244769144768827038028348041182185753467931885208066177641470542037926899626892 : Int) * 1 * 7070787709327685040143893741127152217168989153484667468915925817369801750140140277138019744993126513430522931994578930785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082P06LogY ^ 2) * q11EdgeS003G029082P06LogH1)) = N3.frac (7071866797050573382465475156208480875602659244769144768827038028348041182185753467931885208066177641470542037926899626892) (7070787709327685040143893741127152217168989153484667468915925817369801750140140277138019744993126513430522931994578930785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7070787709327685040143893741127152217168989153484667468915925817369801750140140277138019744993126513430522931994578930785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7070787709327685040143893741127152217168989153484667468915925817369801750140140277138019744993126513430522931994578930785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7071866797050573382465475156208480875602659244769144768827038028348041182185753467931885208066177641470542037926899626892 : Int) * 7070787709327685040143893741127152217168989153484667468915925817369801750140140277138019744993126513430522931994578930785 = (7071866797050573382465475156208480875602659244769144768827038028348041182185753467931885208066177641470542037926899626892 : Int) * 7070787709327685040143893741127152217168989153484667468915925817369801750140140277138019744993126513430522931994578930785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082P06LogY ^ 2) * q11EdgeS003G029082P06LogH1)) = q11EdgeS003G029082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P06LogY ^ 2) 0 5 q11EdgeS003G029082P06LogH1 q11EdgeS003G029082P06LogH0 q11EdgeS003G029082P06LogH1_exact hBridge32
theorem q11EdgeS003G029082P06LogP0_exact : (q11EdgeS003G029082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G029082P06LogP0 := by
  have hBridge1 : q11EdgeS003G029082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G029082P06LogP1_exact : (q11EdgeS003G029082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G029082P06LogP1 := by
  have hBridge1 : q11EdgeS003G029082P06LogP1 = N3.frac (132600092918807699641) (289702946197863186735289) := rfl
  have hBridge2 : q11EdgeS003G029082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082P06LogY = N3.frac (-11515211371) (538240602517) := rfl
  have hInt4 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11515211371 : Int) * (-11515211371 : Int) * (289702946197863186735289 : Int) = (132600092918807699641 : Int) * 538240602517 * 538240602517 := rfl
  have hBridge8 : (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) = N3.frac (132600092918807699641) (289702946197863186735289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P06LogY ^ 2) = (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) := pow_two q11EdgeS003G029082P06LogY
  have hBridge10 : (q11EdgeS003G029082P06LogY ^ 2) = N3.frac (132600092918807699641) (289702946197863186735289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132600092918807699641 : Int) * (289702946197863186735289 : Int) = (132600092918807699641 : Int) * 1 * 289702946197863186735289 := rfl
  have hBridge15 : (q11EdgeS003G029082P06LogP0 * (q11EdgeS003G029082P06LogY ^ 2)) = N3.frac (132600092918807699641) (289702946197863186735289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132600092918807699641 : Int) * 289702946197863186735289 = (132600092918807699641 : Int) * 289702946197863186735289 := rfl
  have hBridge19 : (q11EdgeS003G029082P06LogP0 * (q11EdgeS003G029082P06LogY ^ 2)) = q11EdgeS003G029082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P06LogY ^ 2) 0 q11EdgeS003G029082P06LogP0 q11EdgeS003G029082P06LogP1 q11EdgeS003G029082P06LogP0_exact hBridge19
theorem q11EdgeS003G029082P06LogP2_exact : (q11EdgeS003G029082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G029082P06LogP2 := by
  have hBridge1 : q11EdgeS003G029082P06LogP2 = N3.frac (17582784642076435849617522863586071528881) (83927797035722012243472531587831844882157913521) := rfl
  have hBridge2 : q11EdgeS003G029082P06LogP1 = N3.frac (132600092918807699641) (289702946197863186735289) := rfl
  have hBridge3 : q11EdgeS003G029082P06LogY = N3.frac (-11515211371) (538240602517) := rfl
  have hInt4 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11515211371 : Int) * (-11515211371 : Int) * (289702946197863186735289 : Int) = (132600092918807699641 : Int) * 538240602517 * 538240602517 := rfl
  have hBridge8 : (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) = N3.frac (132600092918807699641) (289702946197863186735289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P06LogY ^ 2) = (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) := pow_two q11EdgeS003G029082P06LogY
  have hBridge10 : (q11EdgeS003G029082P06LogY ^ 2) = N3.frac (132600092918807699641) (289702946197863186735289) := hBridge9.trans hBridge8
  have hInt11 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83927797035722012243472531587831844882157913521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132600092918807699641 : Int) * (132600092918807699641 : Int) * (83927797035722012243472531587831844882157913521 : Int) = (17582784642076435849617522863586071528881 : Int) * 289702946197863186735289 * 289702946197863186735289 := rfl
  have hBridge15 : (q11EdgeS003G029082P06LogP1 * (q11EdgeS003G029082P06LogY ^ 2)) = N3.frac (17582784642076435849617522863586071528881) (83927797035722012243472531587831844882157913521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83927797035722012243472531587831844882157913521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83927797035722012243472531587831844882157913521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17582784642076435849617522863586071528881 : Int) * 83927797035722012243472531587831844882157913521 = (17582784642076435849617522863586071528881 : Int) * 83927797035722012243472531587831844882157913521 := rfl
  have hBridge19 : (q11EdgeS003G029082P06LogP1 * (q11EdgeS003G029082P06LogY ^ 2)) = q11EdgeS003G029082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P06LogY ^ 2) 1 q11EdgeS003G029082P06LogP1 q11EdgeS003G029082P06LogP2 q11EdgeS003G029082P06LogP1_exact hBridge19
theorem q11EdgeS003G029082P06LogP3_exact : (q11EdgeS003G029082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G029082P06LogP3 := by
  have hBridge1 : q11EdgeS003G029082P06LogP3 = N3.frac (2331478877310720374960735257202798126624442682511235504831721) (24314130069144955561142560778496428678920892323573781581934547980942569) := rfl
  have hBridge2 : q11EdgeS003G029082P06LogP2 = N3.frac (17582784642076435849617522863586071528881) (83927797035722012243472531587831844882157913521) := rfl
  have hBridge3 : q11EdgeS003G029082P06LogY = N3.frac (-11515211371) (538240602517) := rfl
  have hInt4 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11515211371 : Int) * (-11515211371 : Int) * (289702946197863186735289 : Int) = (132600092918807699641 : Int) * 538240602517 * 538240602517 := rfl
  have hBridge8 : (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) = N3.frac (132600092918807699641) (289702946197863186735289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P06LogY ^ 2) = (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) := pow_two q11EdgeS003G029082P06LogY
  have hBridge10 : (q11EdgeS003G029082P06LogY ^ 2) = N3.frac (132600092918807699641) (289702946197863186735289) := hBridge9.trans hBridge8
  have hInt11 : (83927797035722012243472531587831844882157913521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24314130069144955561142560778496428678920892323573781581934547980942569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17582784642076435849617522863586071528881 : Int) * (132600092918807699641 : Int) * (24314130069144955561142560778496428678920892323573781581934547980942569 : Int) = (2331478877310720374960735257202798126624442682511235504831721 : Int) * 83927797035722012243472531587831844882157913521 * 289702946197863186735289 := rfl
  have hBridge15 : (q11EdgeS003G029082P06LogP2 * (q11EdgeS003G029082P06LogY ^ 2)) = N3.frac (2331478877310720374960735257202798126624442682511235504831721) (24314130069144955561142560778496428678920892323573781581934547980942569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24314130069144955561142560778496428678920892323573781581934547980942569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24314130069144955561142560778496428678920892323573781581934547980942569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2331478877310720374960735257202798126624442682511235504831721 : Int) * 24314130069144955561142560778496428678920892323573781581934547980942569 = (2331478877310720374960735257202798126624442682511235504831721 : Int) * 24314130069144955561142560778496428678920892323573781581934547980942569 := rfl
  have hBridge19 : (q11EdgeS003G029082P06LogP2 * (q11EdgeS003G029082P06LogY ^ 2)) = q11EdgeS003G029082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P06LogY ^ 2) 2 q11EdgeS003G029082P06LogP2 q11EdgeS003G029082P06LogP3 q11EdgeS003G029082P06LogP2_exact hBridge19
theorem q11EdgeS003G029082P06LogP4_exact : (q11EdgeS003G029082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G029082P06LogP4 := by
  have hBridge1 : q11EdgeS003G029082P06LogP4 = N3.frac (309154315769638978329512247598996831616336172102025036416156244449570912817112161) (7043875115269348585279416571082078944191166647381029116647294254835346088686509835724114617441) := rfl
  have hBridge2 : q11EdgeS003G029082P06LogP3 = N3.frac (2331478877310720374960735257202798126624442682511235504831721) (24314130069144955561142560778496428678920892323573781581934547980942569) := rfl
  have hBridge3 : q11EdgeS003G029082P06LogY = N3.frac (-11515211371) (538240602517) := rfl
  have hInt4 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11515211371 : Int) * (-11515211371 : Int) * (289702946197863186735289 : Int) = (132600092918807699641 : Int) * 538240602517 * 538240602517 := rfl
  have hBridge8 : (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) = N3.frac (132600092918807699641) (289702946197863186735289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P06LogY ^ 2) = (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) := pow_two q11EdgeS003G029082P06LogY
  have hBridge10 : (q11EdgeS003G029082P06LogY ^ 2) = N3.frac (132600092918807699641) (289702946197863186735289) := hBridge9.trans hBridge8
  have hInt11 : (24314130069144955561142560778496428678920892323573781581934547980942569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7043875115269348585279416571082078944191166647381029116647294254835346088686509835724114617441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2331478877310720374960735257202798126624442682511235504831721 : Int) * (132600092918807699641 : Int) * (7043875115269348585279416571082078944191166647381029116647294254835346088686509835724114617441 : Int) = (309154315769638978329512247598996831616336172102025036416156244449570912817112161 : Int) * 24314130069144955561142560778496428678920892323573781581934547980942569 * 289702946197863186735289 := rfl
  have hBridge15 : (q11EdgeS003G029082P06LogP3 * (q11EdgeS003G029082P06LogY ^ 2)) = N3.frac (309154315769638978329512247598996831616336172102025036416156244449570912817112161) (7043875115269348585279416571082078944191166647381029116647294254835346088686509835724114617441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7043875115269348585279416571082078944191166647381029116647294254835346088686509835724114617441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7043875115269348585279416571082078944191166647381029116647294254835346088686509835724114617441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (309154315769638978329512247598996831616336172102025036416156244449570912817112161 : Int) * 7043875115269348585279416571082078944191166647381029116647294254835346088686509835724114617441 = (309154315769638978329512247598996831616336172102025036416156244449570912817112161 : Int) * 7043875115269348585279416571082078944191166647381029116647294254835346088686509835724114617441 := rfl
  have hBridge19 : (q11EdgeS003G029082P06LogP3 * (q11EdgeS003G029082P06LogY ^ 2)) = q11EdgeS003G029082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P06LogY ^ 2) 3 q11EdgeS003G029082P06LogP3 q11EdgeS003G029082P06LogP4 q11EdgeS003G029082P06LogP3_exact hBridge19
theorem q11EdgeS003G029082P06LogP5_exact : (q11EdgeS003G029082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G029082P06LogP5 := by
  have hBridge1 : q11EdgeS003G029082P06LogP5 = N3.frac (40993890997304545039668650494742356098004589400309611380686771567705366130020976357914199589096434201) (2040631373543343445928973662662958792833763103458778490307626498519423304513748997731030229435245747021795939969575449) := rfl
  have hBridge2 : q11EdgeS003G029082P06LogP4 = N3.frac (309154315769638978329512247598996831616336172102025036416156244449570912817112161) (7043875115269348585279416571082078944191166647381029116647294254835346088686509835724114617441) := rfl
  have hBridge3 : q11EdgeS003G029082P06LogY = N3.frac (-11515211371) (538240602517) := rfl
  have hInt4 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11515211371 : Int) * (-11515211371 : Int) * (289702946197863186735289 : Int) = (132600092918807699641 : Int) * 538240602517 * 538240602517 := rfl
  have hBridge8 : (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) = N3.frac (132600092918807699641) (289702946197863186735289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P06LogY ^ 2) = (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) := pow_two q11EdgeS003G029082P06LogY
  have hBridge10 : (q11EdgeS003G029082P06LogY ^ 2) = N3.frac (132600092918807699641) (289702946197863186735289) := hBridge9.trans hBridge8
  have hInt11 : (7043875115269348585279416571082078944191166647381029116647294254835346088686509835724114617441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2040631373543343445928973662662958792833763103458778490307626498519423304513748997731030229435245747021795939969575449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309154315769638978329512247598996831616336172102025036416156244449570912817112161 : Int) * (132600092918807699641 : Int) * (2040631373543343445928973662662958792833763103458778490307626498519423304513748997731030229435245747021795939969575449 : Int) = (40993890997304545039668650494742356098004589400309611380686771567705366130020976357914199589096434201 : Int) * 7043875115269348585279416571082078944191166647381029116647294254835346088686509835724114617441 * 289702946197863186735289 := rfl
  have hBridge15 : (q11EdgeS003G029082P06LogP4 * (q11EdgeS003G029082P06LogY ^ 2)) = N3.frac (40993890997304545039668650494742356098004589400309611380686771567705366130020976357914199589096434201) (2040631373543343445928973662662958792833763103458778490307626498519423304513748997731030229435245747021795939969575449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2040631373543343445928973662662958792833763103458778490307626498519423304513748997731030229435245747021795939969575449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2040631373543343445928973662662958792833763103458778490307626498519423304513748997731030229435245747021795939969575449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40993890997304545039668650494742356098004589400309611380686771567705366130020976357914199589096434201 : Int) * 2040631373543343445928973662662958792833763103458778490307626498519423304513748997731030229435245747021795939969575449 = (40993890997304545039668650494742356098004589400309611380686771567705366130020976357914199589096434201 : Int) * 2040631373543343445928973662662958792833763103458778490307626498519423304513748997731030229435245747021795939969575449 := rfl
  have hBridge19 : (q11EdgeS003G029082P06LogP4 * (q11EdgeS003G029082P06LogY ^ 2)) = q11EdgeS003G029082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P06LogY ^ 2) 4 q11EdgeS003G029082P06LogP4 q11EdgeS003G029082P06LogP5 q11EdgeS003G029082P06LogP4_exact hBridge19
theorem q11EdgeS003G029082P06LogP6_exact : (q11EdgeS003G029082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G029082P06LogP6 := by
  have hBridge1 : q11EdgeS003G029082P06LogP6 = N3.frac (5435793755346057110845495064530711788829210342279344834722518658932202296616676165765495592112541381231988625936527821841) (591176921019298881496711222154906284978796245720697562047098213228380445993569940530813572730425008197205200589920124150727010310809676319761) := rfl
  have hBridge2 : q11EdgeS003G029082P06LogP5 = N3.frac (40993890997304545039668650494742356098004589400309611380686771567705366130020976357914199589096434201) (2040631373543343445928973662662958792833763103458778490307626498519423304513748997731030229435245747021795939969575449) := rfl
  have hBridge3 : q11EdgeS003G029082P06LogY = N3.frac (-11515211371) (538240602517) := rfl
  have hInt4 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11515211371 : Int) * (-11515211371 : Int) * (289702946197863186735289 : Int) = (132600092918807699641 : Int) * 538240602517 * 538240602517 := rfl
  have hBridge8 : (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) = N3.frac (132600092918807699641) (289702946197863186735289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P06LogY ^ 2) = (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) := pow_two q11EdgeS003G029082P06LogY
  have hBridge10 : (q11EdgeS003G029082P06LogY ^ 2) = N3.frac (132600092918807699641) (289702946197863186735289) := hBridge9.trans hBridge8
  have hInt11 : (2040631373543343445928973662662958792833763103458778490307626498519423304513748997731030229435245747021795939969575449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (591176921019298881496711222154906284978796245720697562047098213228380445993569940530813572730425008197205200589920124150727010310809676319761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40993890997304545039668650494742356098004589400309611380686771567705366130020976357914199589096434201 : Int) * (132600092918807699641 : Int) * (591176921019298881496711222154906284978796245720697562047098213228380445993569940530813572730425008197205200589920124150727010310809676319761 : Int) = (5435793755346057110845495064530711788829210342279344834722518658932202296616676165765495592112541381231988625936527821841 : Int) * 2040631373543343445928973662662958792833763103458778490307626498519423304513748997731030229435245747021795939969575449 * 289702946197863186735289 := rfl
  have hBridge15 : (q11EdgeS003G029082P06LogP5 * (q11EdgeS003G029082P06LogY ^ 2)) = N3.frac (5435793755346057110845495064530711788829210342279344834722518658932202296616676165765495592112541381231988625936527821841) (591176921019298881496711222154906284978796245720697562047098213228380445993569940530813572730425008197205200589920124150727010310809676319761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (591176921019298881496711222154906284978796245720697562047098213228380445993569940530813572730425008197205200589920124150727010310809676319761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (591176921019298881496711222154906284978796245720697562047098213228380445993569940530813572730425008197205200589920124150727010310809676319761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5435793755346057110845495064530711788829210342279344834722518658932202296616676165765495592112541381231988625936527821841 : Int) * 591176921019298881496711222154906284978796245720697562047098213228380445993569940530813572730425008197205200589920124150727010310809676319761 = (5435793755346057110845495064530711788829210342279344834722518658932202296616676165765495592112541381231988625936527821841 : Int) * 591176921019298881496711222154906284978796245720697562047098213228380445993569940530813572730425008197205200589920124150727010310809676319761 := rfl
  have hBridge19 : (q11EdgeS003G029082P06LogP5 * (q11EdgeS003G029082P06LogY ^ 2)) = q11EdgeS003G029082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P06LogY ^ 2) 5 q11EdgeS003G029082P06LogP5 q11EdgeS003G029082P06LogP6 q11EdgeS003G029082P06LogP5_exact hBridge19
def q11EdgeS003G029082P06LogPositive : QI := ⟨((178767481469 : Rat) / 274877906944), ((357534962939 : Rat) / 549755813888)⟩
theorem q11EdgeS003G029082P06LogPositive_exact : logPos q11EdgeS003G029082P06LogArgument q11EdgeS003G029082P06LogK = q11EdgeS003G029082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G029082P06LogArgument q11EdgeS003G029082P06LogK q11EdgeS003G029082P06LogDown q11EdgeS003G029082P06LogUp q11EdgeS003G029082P06LogY q11EdgeS003G029082P06LogH0 q11EdgeS003G029082P06LogP6 q11EdgeS003G029082P06LogPositive
    q11EdgeS003G029082P06LogDown_exact q11EdgeS003G029082P06LogUp_exact q11EdgeS003G029082P06LogY_exact q11EdgeS003G029082P06LogH0_exact q11EdgeS003G029082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P06LogDown = N3.frac (263362695573) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G029082P06LogUp = N3.frac (1053450782293) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G029082P06LogY = N3.frac (-11515211371) (538240602517) := rfl
  have hBridge7 : q11EdgeS003G029082P06LogH0 = N3.frac (7071866797050573382465475156208480875602659244769144768827038028348041182185753467931885208066177641470542037926899626892) (7070787709327685040143893741127152217168989153484667468915925817369801750140140277138019744993126513430522931994578930785) := rfl
  have hBridge8 : q11EdgeS003G029082P06LogP6 = N3.frac (5435793755346057110845495064530711788829210342279344834722518658932202296616676165765495592112541381231988625936527821841) (591176921019298881496711222154906284978796245720697562047098213228380445993569940530813572730425008197205200589920124150727010310809676319761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (263362695573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263362695572 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G029082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (538240602517 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 538240602516 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-11515211371 : Int) * 1 < (0 : Int) * 538240602517 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11515211370 rfl
  have hBridge16 : q11EdgeS003G029082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G029082P06LogY) = N3.frac (11515211371) (538240602517) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-11515211371) (538240602517))
  have hInt18 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7070787709327685040143893741127152217168989153484667468915925817369801750140140277138019744993126513430522931994578930785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3805785036938331456995856699602703632077409153979425208590697280757997798196270191953667107913343108612452155535147580283432039785845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-11515211371 : Int) * (7071866797050573382465475156208480875602659244769144768827038028348041182185753467931885208066177641470542037926899626892 : Int) * (3805785036938331456995856699602703632077409153979425208590697280757997798196270191953667107913343108612452155535147580283432039785845 : Int) = (-81434040955594111875836371533689900225375778213203928111942274636282784166681670968131928401390349697567546836669347850362415788932 : Int) * 538240602517 * 7070787709327685040143893741127152217168989153484667468915925817369801750140140277138019744993126513430522931994578930785 := rfl
  have hBridge22 : (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogH0) = N3.frac (-81434040955594111875836371533689900225375778213203928111942274636282784166681670968131928401390349697567546836669347850362415788932) (3805785036938331456995856699602703632077409153979425208590697280757997798196270191953667107913343108612452155535147580283432039785845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3805785036938331456995856699602703632077409153979425208590697280757997798196270191953667107913343108612452155535147580283432039785845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3805785036938331456995856699602703632077409153979425208590697280757997798196270191953667107913343108612452155535147580283432039785845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-81434040955594111875836371533689900225375778213203928111942274636282784166681670968131928401390349697567546836669347850362415788932 : Int) * (3805785036938331456995856699602703632077409153979425208590697280757997798196270191953667107913343108612452155535147580283432039785845 : Int) = (-162868081911188223751672743067379800450751556426407856223884549272565568333363341936263856802780699395135093673338695700724831577864 : Int) * 1 * 3805785036938331456995856699602703632077409153979425208590697280757997798196270191953667107913343108612452155535147580283432039785845 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogH0)) = N3.frac (-162868081911188223751672743067379800450751556426407856223884549272565568333363341936263856802780699395135093673338695700724831577864) (3805785036938331456995856699602703632077409153979425208590697280757997798196270191953667107913343108612452155535147580283432039785845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (591176921019298881496711222154906284978796245720697562047098213228380445993569940530813572730425008197205200589920124150727010310809676319761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (318195422163572351761694030966612197934657397866085838693763134219517630975680263499084956190625357229548391121004451459790748953276271620461907793438437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11515211371 : Int) * (5435793755346057110845495064530711788829210342279344834722518658932202296616676165765495592112541381231988625936527821841 : Int) * (318195422163572351761694030966612197934657397866085838693763134219517630975680263499084956190625357229548391121004451459790748953276271620461907793438437 : Int) = (62594314061971708882823452191208431169449873710365913699226862491095766604072664212247515761744714424870641414326970698321345354011 : Int) * 538240602517 * 591176921019298881496711222154906284978796245720697562047098213228380445993569940530813572730425008197205200589920124150727010310809676319761 := rfl
  have hBridge32 : ((-q11EdgeS003G029082P06LogY) * q11EdgeS003G029082P06LogP6) = N3.frac (62594314061971708882823452191208431169449873710365913699226862491095766604072664212247515761744714424870641414326970698321345354011) (318195422163572351761694030966612197934657397866085838693763134219517630975680263499084956190625357229548391121004451459790748953276271620461907793438437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (538240602517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-11515211371 : Int) * (-11515211371 : Int) * (289702946197863186735289 : Int) = (132600092918807699641 : Int) * 538240602517 * 538240602517 := rfl
  have hBridge37 : (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) = N3.frac (132600092918807699641) (289702946197863186735289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G029082P06LogY ^ 2) = (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogY) := pow_two q11EdgeS003G029082P06LogY
  have hBridge39 : (q11EdgeS003G029082P06LogY ^ 2) = N3.frac (132600092918807699641) (289702946197863186735289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 289702946197863186735289 - (132600092918807699641 : Int) * 1) * (289702946197863186735289 : Int) = (289570346104944379035648 : Int) * 1 * 289702946197863186735289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G029082P06LogY ^ 2)) = N3.frac (289570346104944379035648) (289702946197863186735289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (318195422163572351761694030966612197934657397866085838693763134219517630975680263499084956190625357229548391121004451459790748953276271620461907793438437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (289702946197863186735289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (318049780763997451113889819947401437220171903757066319538906788682224330687708525331326349589660933100455830879341038455815400795090119162580831708381184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (289570346104944379035648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (62594314061971708882823452191208431169449873710365913699226862491095766604072664212247515761744714424870641414326970698321345354011 : Int) * 289702946197863186735289 * (318049780763997451113889819947401437220171903757066319538906788682224330687708525331326349589660933100455830879341038455815400795090119162580831708381184 : Int) = (62594314061971708882823452191208431169449873710365913699226862491095766604072664212247515761744714424870641414326970698321345354011 : Int) * 318195422163572351761694030966612197934657397866085838693763134219517630975680263499084956190625357229548391121004451459790748953276271620461907793438437 * (289570346104944379035648 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G029082P06LogY) * q11EdgeS003G029082P06LogP6) / ((1 : Rat) - (q11EdgeS003G029082P06LogY ^ 2))) = N3.frac (62594314061971708882823452191208431169449873710365913699226862491095766604072664212247515761744714424870641414326970698321345354011) (318049780763997451113889819947401437220171903757066319538906788682224330687708525331326349589660933100455830879341038455815400795090119162580831708381184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (318049780763997451113889819947401437220171903757066319538906788682224330687708525331326349589660933100455830879341038455815400795090119162580831708381184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (159024890381998725556944909973700718610085951878533159769453394341112165343854262665663174794830466550227915439670519227907700397545059581290415854190592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (62594314061971708882823452191208431169449873710365913699226862491095766604072664212247515761744714424870641414326970698321345354011 : Int) * (159024890381998725556944909973700718610085951878533159769453394341112165343854262665663174794830466550227915439670519227907700397545059581290415854190592 : Int) = (62594314061971708882823452191208431169449873710365913699226862491095766604072664212247515761744714424870641414326970698321345354011 : Int) * 1 * 318049780763997451113889819947401437220171903757066319538906788682224330687708525331326349589660933100455830879341038455815400795090119162580831708381184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G029082P06LogY) * q11EdgeS003G029082P06LogP6) / ((1 : Rat) - (q11EdgeS003G029082P06LogY ^ 2)))) = N3.frac (62594314061971708882823452191208431169449873710365913699226862491095766604072664212247515761744714424870641414326970698321345354011) (159024890381998725556944909973700718610085951878533159769453394341112165343854262665663174794830466550227915439670519227907700397545059581290415854190592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G029082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G029082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G029082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G029082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1053450782293 : Int) * 274877906944 - (263362695573 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G029082P06LogUp - q11EdgeS003G029082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1053450782292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (263362695573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1053450782292 : Int) = (1 : Int) * 1099511627776 * (263362695573 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G029082P06LogUp - q11EdgeS003G029082P06LogDown) / q11EdgeS003G029082P06LogDown) = N3.frac (1) (1053450782292) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3805785036938331456995856699602703632077409153979425208590697280757997798196270191953667107913343108612452155535147580283432039785845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (159024890381998725556944909973700718610085951878533159769453394341112165343854262665663174794830466550227915439670519227907700397545059581290415854190592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (183673748391208528018271371019624329994649274419705799533718670463984550972151673378840966888029188865513242332819449708233393959164543816390430311590133760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-162868081911188223751672743067379800450751556426407856223884549272565568333363341936263856802780699395135093673338695700724831577864 : Int) * 159024890381998725556944909973700718610085951878533159769453394341112165343854262665663174794830466550227915439670519227907700397545059581290415854190592 - (62594314061971708882823452191208431169449873710365913699226862491095766604072664212247515761744714424870641414326970698321345354011 : Int) * 3805785036938331456995856699602703632077409153979425208590697280757997798196270191953667107913343108612452155535147580283432039785845) * (183673748391208528018271371019624329994649274419705799533718670463984550972151673378840966888029188865513242332819449708233393959164543816390430311590133760 : Int) = (-7860294474745200824037962593823686350870901489738753031799002196224855326947940023876471150842581482436469169078940393150848262007467575340222224307832017 : Int) * 3805785036938331456995856699602703632077409153979425208590697280757997798196270191953667107913343108612452155535147580283432039785845 * 159024890381998725556944909973700718610085951878533159769453394341112165343854262665663174794830466550227915439670519227907700397545059581290415854190592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P06LogY) * q11EdgeS003G029082P06LogP6) / ((1 : Rat) - (q11EdgeS003G029082P06LogY ^ 2))))) = N3.frac (-7860294474745200824037962593823686350870901489738753031799002196224855326947940023876471150842581482436469169078940393150848262007467575340222224307832017) (183673748391208528018271371019624329994649274419705799533718670463984550972151673378840966888029188865513242332819449708233393959164543816390430311590133760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G029082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (183673748391208528018271371019624329994649274419705799533718670463984550972151673378840966888029188865513242332819449708233393959164543816390430311590133760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17516493643875935365512024976694519996132781450243549302455775305174307915892760599025818527987402807761501534730858774970378299633459455145876914176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7860294474745200824037962593823686350870901489738753031799002196224855326947940023876471150842581482436469169078940393150848262007467575340222224307832017 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 183673748391208528018271371019624329994649274419705799533718670463984550972151673378840966888029188865513242332819449708233393959164543816390430311590133760) * (17516493643875935365512024976694519996132781450243549302455775305174307915892760599025818527987402807761501534730858774970378299633459455145876914176000000000000000000000 : Int) = (11391892086553361991736725987140914852081872024658361460111629122853546428732961584068059312480702743752898193282969121916240806912316253651971004032305150172034260704767 : Int) * 183673748391208528018271371019624329994649274419705799533718670463984550972151673378840966888029188865513242332819449708233393959164543816390430311590133760 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P06LogY) * q11EdgeS003G029082P06LogP6) / ((1 : Rat) - (q11EdgeS003G029082P06LogY ^ 2))))) + ((q11EdgeS003G029082P06LogK : Rat) * L2.lo)) = N3.frac (11391892086553361991736725987140914852081872024658361460111629122853546428732961584068059312480702743752898193282969121916240806912316253651971004032305150172034260704767) (17516493643875935365512024976694519996132781450243549302455775305174307915892760599025818527987402807761501534730858774970378299633459455145876914176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3805785036938331456995856699602703632077409153979425208590697280757997798196270191953667107913343108612452155535147580283432039785845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (159024890381998725556944909973700718610085951878533159769453394341112165343854262665663174794830466550227915439670519227907700397545059581290415854190592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (183673748391208528018271371019624329994649274419705799533718670463984550972151673378840966888029188865513242332819449708233393959164543816390430311590133760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-162868081911188223751672743067379800450751556426407856223884549272565568333363341936263856802780699395135093673338695700724831577864 : Int) * 159024890381998725556944909973700718610085951878533159769453394341112165343854262665663174794830466550227915439670519227907700397545059581290415854190592 + (62594314061971708882823452191208431169449873710365913699226862491095766604072664212247515761744714424870641414326970698321345354011 : Int) * 3805785036938331456995856699602703632077409153979425208590697280757997798196270191953667107913343108612452155535147580283432039785845) * (183673748391208528018271371019624329994649274419705799533718670463984550972151673378840966888029188865513242332819449708233393959164543816390430311590133760 : Int) = (-7860294474745200823893369728340531703351579315177061555797572987953910066302725971522039929987173628106177407669310102829397080340372273027099916540066607 : Int) * 3805785036938331456995856699602703632077409153979425208590697280757997798196270191953667107913343108612452155535147580283432039785845 * 159024890381998725556944909973700718610085951878533159769453394341112165343854262665663174794830466550227915439670519227907700397545059581290415854190592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P06LogY) * q11EdgeS003G029082P06LogP6) / ((1 : Rat) - (q11EdgeS003G029082P06LogY ^ 2))))) = N3.frac (-7860294474745200823893369728340531703351579315177061555797572987953910066302725971522039929987173628106177407669310102829397080340372273027099916540066607) (183673748391208528018271371019624329994649274419705799533718670463984550972151673378840966888029188865513242332819449708233393959164543816390430311590133760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (183673748391208528018271371019624329994649274419705799533718670463984550972151673378840966888029188865513242332819449708233393959164543816390430311590133760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1053450782292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (183673748391208528018271371019624329994649274419705799533718670463984550972151673378840966888029188865513242332819449708233393959164543816390430311590133760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7860294474745200823893369728340531703351579315177061555797572987953910066302725971522039929987173628106177407669310102829397080340372273027099916540066607 : Int) * 1053450782292 + (1 : Int) * 183673748391208528018271371019624329994649274419705799533718670463984550972151673378840966888029188865513242332819449708233393959164543816390430311590133760) * (183673748391208528018271371019624329994649274419705799533718670463984550972151673378840966888029188865513242332819449708233393959164543816390430311590133760 : Int) = (-7860294474570846453021302682190075864073754160052230741325544619657643153548680844762648055175220107298084485498457218067923328491296272797566315273665327 : Int) * 183673748391208528018271371019624329994649274419705799533718670463984550972151673378840966888029188865513242332819449708233393959164543816390430311590133760 * 1053450782292 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P06LogY) * q11EdgeS003G029082P06LogP6) / ((1 : Rat) - (q11EdgeS003G029082P06LogY ^ 2))))) + ((q11EdgeS003G029082P06LogUp - q11EdgeS003G029082P06LogDown) / q11EdgeS003G029082P06LogDown)) = N3.frac (-7860294474570846453021302682190075864073754160052230741325544619657643153548680844762648055175220107298084485498457218067923328491296272797566315273665327) (183673748391208528018271371019624329994649274419705799533718670463984550972151673378840966888029188865513242332819449708233393959164543816390430311590133760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G029082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (183673748391208528018271371019624329994649274419705799533718670463984550972151673378840966888029188865513242332819449708233393959164543816390430311590133760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17516493643875935365512024976694519996132781450243549302455775305174307915892760599025818527987402807761501534730858774970378299633459455145876914176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7860294474570846453021302682190075864073754160052230741325544619657643153548680844762648055175220107298084485498457218067923328491296272797566315273665327 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 183673748391208528018271371019624329994649274419705799533718670463984550972151673378840966888029188865513242332819449708233393959164543816390430311590133760) * (17516493643875935365512024976694519996132781450243549302455775305174307915892760599025818527987402807761501534730858774970378299633459455145876914176000000000000000000000 : Int) = (11391892086569989720313417963690522988718169126700192154354879669403049561832801543172388197238651909909402409521802774789131105359828952040155484984885719803266563400193 : Int) * 183673748391208528018271371019624329994649274419705799533718670463984550972151673378840966888029188865513242332819449708233393959164543816390430311590133760 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P06LogY) * q11EdgeS003G029082P06LogP6) / ((1 : Rat) - (q11EdgeS003G029082P06LogY ^ 2))))) + ((q11EdgeS003G029082P06LogUp - q11EdgeS003G029082P06LogDown) / q11EdgeS003G029082P06LogDown)) + ((q11EdgeS003G029082P06LogK : Rat) * L2.hi)) = N3.frac (11391892086569989720313417963690522988718169126700192154354879669403049561832801543172388197238651909909402409521802774789131105359828952040155484984885719803266563400193) (17516493643875935365512024976694519996132781450243549302455775305174307915892760599025818527987402807761501534730858774970378299633459455145876914176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17516493643875935365512024976694519996132781450243549302455775305174307915892760599025818527987402807761501534730858774970378299633459455145876914176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (715069925876 : Int) * 17516493643875935365512024976694519996132781450243549302455775305174307915892760599025818527987402807761501534730858774970378299633459455145876914176000000000000000000000 ≤ (11391892086553361991736725987140914852081872024658361460111629122853546428732961584068059312480702743752898193282969121916240806912316253651971004032305150172034260704767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1029881862966384490576692172285533974069237442118679296806275233533804613541950016793349164367327687711424788578751124379785994767191447460961737025516420739117132808192 rfl
  have hInt115 : (11391892086553361991736725987140914852081872024658361460111629122853546428732961584068059312480702743752898193282969121916240806912316253651971004032305150172034260704767 : Int) * 1099511627776 < ((715069925876 : Int)+1) * 17516493643875935365512024976694519996132781450243549302455775305174307915892760599025818527987402807761501534730858774970378299633459455145876914176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16486611780909550874935332804408986022063544008124870005649500071640503302350810582232469363620075120050076746152107650590592304866268007684915177150483579260882867191807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P06LogY) * q11EdgeS003G029082P06LogP6) / ((1 : Rat) - (q11EdgeS003G029082P06LogY ^ 2))))) + ((q11EdgeS003G029082P06LogK : Rat) * L2.lo))) = N3.frac (715069925876) 1099511627776 := root129_rdn_cert (715069925876 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17516493643875935365512024976694519996132781450243549302455775305174307915892760599025818527987402807761501534730858774970378299633459455145876914176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((715069925878 : Int)-1) * 17516493643875935365512024976694519996132781450243549302455775305174307915892760599025818527987402807761501534730858774970378299633459455145876914176000000000000000000000 < (11391892086569989720313417963690522988718169126700192154354879669403049561832801543172388197238651909909402409521802774789131105359828952040155484984885719803266563400193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1795769132666555914483129523500261929101295862271690932396349966976514857539112506034934072579765246517005307807643217312540398356582169868614005875057606179710742560767 rfl
  have hInt119 : (11391892086569989720313417963690522988718169126700192154354879669403049561832801543172388197238651909909402409521802774789131105359828952040155484984885719803266563400193 : Int) * 1099511627776 ≤ (715069925878 : Int) * 17516493643875935365512024976694519996132781450243549302455775305174307915892760599025818527987402807761501534730858774970378299633459455145876914176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15720724511209379451028895453194258067031485587971858370059425338197793058353648092990884455407637561244496226923215557657837901276877285277262908300942393820289257439232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P06LogY) * q11EdgeS003G029082P06LogP6) / ((1 : Rat) - (q11EdgeS003G029082P06LogY ^ 2))))) + ((q11EdgeS003G029082P06LogUp - q11EdgeS003G029082P06LogDown) / q11EdgeS003G029082P06LogDown)) + ((q11EdgeS003G029082P06LogK : Rat) * L2.hi))) = N3.frac (715069925878) 1099511627776 := root129_rup_cert (715069925878 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G029082P06LogPositive.lo = N3.frac (178767481469) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G029082P06LogPositive.hi = N3.frac (357534962939) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (715069925876 : Int) * 274877906944 = (178767481469 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P06LogY) * q11EdgeS003G029082P06LogP6) / ((1 : Rat) - (q11EdgeS003G029082P06LogY ^ 2))))) + ((q11EdgeS003G029082P06LogK : Rat) * L2.lo))) = q11EdgeS003G029082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (715069925878 : Int) * 549755813888 = (357534962939 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G029082P06LogY * q11EdgeS003G029082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P06LogY) * q11EdgeS003G029082P06LogP6) / ((1 : Rat) - (q11EdgeS003G029082P06LogY ^ 2))))) + ((q11EdgeS003G029082P06LogUp - q11EdgeS003G029082P06LogDown) / q11EdgeS003G029082P06LogDown)) + ((q11EdgeS003G029082P06LogK : Rat) * L2.hi))) = q11EdgeS003G029082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G029082P06LogValue : QI := ⟨((178767481469 : Rat) / 274877906944), ((357534962939 : Rat) / 549755813888)⟩
theorem q11EdgeS003G029082P06LogValue_exact : logI q11EdgeS003G029082P06LogArgument = q11EdgeS003G029082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G029082P06LogArgument q11EdgeS003G029082P06LogK q11EdgeS003G029082P06LogPositive q11EdgeS003G029082P06LogValue q11EdgeS003G029082P06LogK_exact q11EdgeS003G029082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P06LogArgument = N3.frac (51168196475386011388861767160398730623029041) (26702731604872760189284668915924876025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26702731604872760189284668915924876025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26702731604872760189284668915924876024999999 rfl
  have hInt7 : (0 : Int) * 26702731604872760189284668915924876025000000 < (51168196475386011388861767160398730623029041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51168196475386011388861767160398730623029040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G029082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082P06LogPositive.lo = N3.frac (178767481469) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G029082P06LogPositive.hi = N3.frac (357534962939) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G029082P06LogValue.lo = N3.frac (178767481469) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G029082P06LogValue.hi = N3.frac (357534962939) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (178767481469 : Int) * 274877906944 = (178767481469 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G029082P06LogPositive.lo = q11EdgeS003G029082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (357534962939 : Int) * 549755813888 = (357534962939 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G029082P06LogPositive.hi = q11EdgeS003G029082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G029082P06AtanMagnitude : Rat := ((6839377630426733527929 : Rat) / 2095497579050000000000)
def q11EdgeS003G029082P06AtanReduced : Rat := ((2095497579050000000000 : Rat) / 6839377630426733527929)
def q11EdgeS003G029082P06AtanRatio : Rat := ((1542612685773266472071 : Rat) / 29453008100756934111716)
def q11EdgeS003G029082P06AtanDown : Rat := ((28793673287 : Rat) / 549755813888)
def q11EdgeS003G029082P06AtanUp : Rat := ((57587346575 : Rat) / 1099511627776)
def q11EdgeS003G029082P06AtanIndex : Nat := 1
theorem q11EdgeS003G029082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G029082P06AtanArgument = q11EdgeS003G029082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G029082P06AtanArgument = N3.frac (6839377630426733527929) (2095497579050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (0 : Int) * 2095497579050000000000 ≤ (6839377630426733527929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6839377630426733527929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G029082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G029082P06AtanMagnitude = N3.frac (6839377630426733527929) (2095497579050000000000) := rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6839377630426733527929 : Int) * 2095497579050000000000 = (6839377630426733527929 : Int) * 2095497579050000000000 := rfl
  have hBridge11 : q11EdgeS003G029082P06AtanArgument = q11EdgeS003G029082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G029082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G029082P06AtanMagnitude = q11EdgeS003G029082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G029082P06AtanMagnitude = N3.frac (6839377630426733527929) (2095497579050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (1 : Int) * 2095497579050000000000 < (6839377630426733527929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4743880051376733527928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G029082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6839377630426733527929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6839377630426733527929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2095497579050000000000 * (6839377630426733527929 : Int) = (2095497579050000000000 : Int) * 1 * (6839377630426733527929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G029082P06AtanMagnitude) = N3.frac (2095497579050000000000) (6839377630426733527929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G029082P06AtanReduced = N3.frac (2095497579050000000000) (6839377630426733527929) := rfl
  have hInt14 : (6839377630426733527929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6839377630426733527929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2095497579050000000000 : Int) * 6839377630426733527929 = (2095497579050000000000 : Int) * 6839377630426733527929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G029082P06AtanMagnitude) = q11EdgeS003G029082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G029082P06AtanIndex_exact : atIdx q11EdgeS003G029082P06AtanReduced = q11EdgeS003G029082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G029082P06AtanReduced = N3.frac (2095497579050000000000) (6839377630426733527929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6839377630426733527929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6839377630426733527928 rfl
  have hInt12 : (1 : Int) * 6839377630426733527929 ≤ (2095497579050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9924603001973266472071 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G029082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6839377630426733527929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6839377630426733527928 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2095497579050000000000 : Int) * 8 < (3 : Int) * 6839377630426733527929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3754152258880200583786 rfl
  have hBridge25 : q11EdgeS003G029082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G029082P06AtanIndex]
theorem q11EdgeS003G029082P06AtanRatio_exact : (q11EdgeS003G029082P06AtanReduced - (q11EdgeS003G029082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G029082P06AtanReduced * ((q11EdgeS003G029082P06AtanIndex : Rat) / 4)) = q11EdgeS003G029082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G029082P06AtanReduced = N3.frac (2095497579050000000000) (6839377630426733527929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G029082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G029082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G029082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G029082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6839377630426733527929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27357510521706934111716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2095497579050000000000 : Int) * 4 - (1 : Int) * 6839377630426733527929) * (27357510521706934111716 : Int) = (1542612685773266472071 : Int) * 6839377630426733527929 * 4 := rfl
  have hBridge16 : (q11EdgeS003G029082P06AtanReduced - ((q11EdgeS003G029082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1542612685773266472071) (27357510521706934111716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6839377630426733527929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6839377630426733527929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2095497579050000000000 : Int) * (1 : Int) * (6839377630426733527929 : Int) = (523874394762500000000 : Int) * 6839377630426733527929 * 4 := rfl
  have hBridge22 : (q11EdgeS003G029082P06AtanReduced * ((q11EdgeS003G029082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (523874394762500000000) (6839377630426733527929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6839377630426733527929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6839377630426733527929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6839377630426733527929 + (523874394762500000000 : Int) * 1) * (6839377630426733527929 : Int) = (7363252025189233527929 : Int) * 1 * 6839377630426733527929 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G029082P06AtanReduced * ((q11EdgeS003G029082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7363252025189233527929) (6839377630426733527929) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27357510521706934111716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6839377630426733527929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29453008100756934111716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7363252025189233527929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1542612685773266472071 : Int) * 6839377630426733527929 * (29453008100756934111716 : Int) = (1542612685773266472071 : Int) * 27357510521706934111716 * (7363252025189233527929 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082P06AtanReduced - ((q11EdgeS003G029082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082P06AtanReduced * ((q11EdgeS003G029082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1542612685773266472071) (29453008100756934111716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G029082P06AtanRatio = N3.frac (1542612685773266472071) (29453008100756934111716) := rfl
  have hInt35 : (29453008100756934111716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29453008100756934111716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1542612685773266472071 : Int) * 29453008100756934111716 = (1542612685773266472071 : Int) * 29453008100756934111716 := rfl
  have hBridge38 : ((q11EdgeS003G029082P06AtanReduced - ((q11EdgeS003G029082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082P06AtanReduced * ((q11EdgeS003G029082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G029082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G029082P06AtanDown_exact : rdn q11EdgeS003G029082P06AtanRatio = q11EdgeS003G029082P06AtanDown := by
  have hBridge1 : q11EdgeS003G029082P06AtanRatio = N3.frac (1542612685773266472071) (29453008100756934111716) := rfl
  have hInt2 : 0 < (29453008100756934111716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (57587346574 : Int) * 29453008100756934111716 ≤ (1542612685773266472071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17352339546317925983112 rfl
  have hInt4 : (1542612685773266472071 : Int) * 1099511627776 < ((57587346574 : Int)+1) * 29453008100756934111716 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12100668554439008128603 rfl
  have hBridge5 : (rdn q11EdgeS003G029082P06AtanRatio) = N3.frac (57587346574) 1099511627776 := root129_rdn_cert (57587346574 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082P06AtanDown = N3.frac (28793673287) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57587346574 : Int) * 549755813888 = (28793673287 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G029082P06AtanRatio) = q11EdgeS003G029082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G029082P06AtanUp_exact : rup q11EdgeS003G029082P06AtanRatio = q11EdgeS003G029082P06AtanUp := by
  have hBridge1 : q11EdgeS003G029082P06AtanRatio = N3.frac (1542612685773266472071) (29453008100756934111716) := rfl
  have hInt2 : 0 < (29453008100756934111716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((57587346575 : Int)-1) * 29453008100756934111716 < (1542612685773266472071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17352339546317925983111 rfl
  have hInt4 : (1542612685773266472071 : Int) * 1099511627776 ≤ (57587346575 : Int) * 29453008100756934111716 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12100668554439008128604 rfl
  have hBridge5 : (rup q11EdgeS003G029082P06AtanRatio) = N3.frac (57587346575) 1099511627776 := root129_rup_cert (57587346575 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082P06AtanUp = N3.frac (57587346575) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57587346575 : Int) * 1099511627776 = (57587346575 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G029082P06AtanRatio) = q11EdgeS003G029082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G029082P06AtanH0 : Rat := ((8729812239668172029906295356757789485667713319625267049417626487828064137838031136932122060964906351075639319573653271797 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G029082P06AtanH1 : Rat := ((9621142195928260079453087295163898965268908987670877636129083809449256414035051483249513207605627 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G029082P06AtanH2 : Rat := ((19094233849373100142148269110558170323459534474532826110063509621291484437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G029082P06AtanH3 : Rat := ((9023790584759613866929633634503107479556570247135 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G029082P06AtanH4 : Rat := ((3317084323348003753982663 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G029082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082P06AtanP1 : Rat := ((829075621358497384369 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G029082P06AtanP2 : Rat := ((687366385930978524273729110897414525528161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G029082P06AtanP3 : Rat := ((569878713516670734609333938523895276685055475749573896750715409 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G029082P06AtanP4 : Rat := ((472472548507814911352056871512530279870706691473394355981872411562354331156004041921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G029082P06AtanP5 : Rat := ((391715471728949443808473620051856244810485164084719711060363685732375025649389999401169001059670326132849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G029082P06AtanP6 : Rat := ((324761748119415675834812213348185902955908188632583352488563387570055485000087712862199418125201396894680714386300553310037281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G029082P06AtanH6_exact : hsum (-q11EdgeS003G029082P06AtanDown ^ 2) 6 0 = q11EdgeS003G029082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G029082P06AtanDown = N3.frac (28793673287) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28793673287 : Int) * (28793673287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829075621358497384369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P06AtanDown ^ 2) = (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) := pow_two q11EdgeS003G029082P06AtanDown
  have hBridge8 : (q11EdgeS003G029082P06AtanDown ^ 2) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P06AtanDown ^ 2)) = N3.frac (-829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G029082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G029082P06AtanH5_exact : hsum (-q11EdgeS003G029082P06AtanDown ^ 2) 5 1 = q11EdgeS003G029082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G029082P06AtanDown = N3.frac (28793673287) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28793673287 : Int) * (28793673287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829075621358497384369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P06AtanDown ^ 2) = (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) := pow_two q11EdgeS003G029082P06AtanDown
  have hBridge8 : (q11EdgeS003G029082P06AtanDown ^ 2) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P06AtanDown ^ 2)) = N3.frac (-829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-829075621358497384369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P06AtanDown ^ 2)) * q11EdgeS003G029082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082P06AtanDown ^ 2)) * q11EdgeS003G029082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082P06AtanDown ^ 2)) * q11EdgeS003G029082P06AtanH6)) = q11EdgeS003G029082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P06AtanDown ^ 2) 5 0 q11EdgeS003G029082P06AtanH6 q11EdgeS003G029082P06AtanH5 q11EdgeS003G029082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_142c155a9615e5f1 : q11EdgeS003G029082P06AtanH4 = N3.frac (3317084323348003753982663) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G029082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P06AtanH4_exact : hsum (-q11EdgeS003G029082P06AtanDown ^ 2) 4 2 = q11EdgeS003G029082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G029082P06AtanDown = N3.frac (28793673287) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28793673287 : Int) * (28793673287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829075621358497384369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P06AtanDown ^ 2) = (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) := pow_two q11EdgeS003G029082P06AtanDown
  have hBridge8 : (q11EdgeS003G029082P06AtanDown ^ 2) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P06AtanDown ^ 2)) = N3.frac (-829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P06AtanH4 = N3.frac (3317084323348003753982663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_142c155a9615e5f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-829075621358497384369 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-829075621358497384369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P06AtanDown ^ 2)) * q11EdgeS003G029082P06AtanH5) = N3.frac (-829075621358497384369) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-829075621358497384369 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317084323348003753982663 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082P06AtanDown ^ 2)) * q11EdgeS003G029082P06AtanH5)) = N3.frac (3317084323348003753982663) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317084323348003753982663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317084323348003753982663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082P06AtanDown ^ 2)) * q11EdgeS003G029082P06AtanH5)) = q11EdgeS003G029082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P06AtanDown ^ 2) 4 1 q11EdgeS003G029082P06AtanH5 q11EdgeS003G029082P06AtanH4 q11EdgeS003G029082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8571033953bd83cf : q11EdgeS003G029082P06AtanH3 = N3.frac (9023790584759613866929633634503107479556570247135) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G029082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P06AtanH3_exact : hsum (-q11EdgeS003G029082P06AtanDown ^ 2) 3 3 = q11EdgeS003G029082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G029082P06AtanDown = N3.frac (28793673287) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28793673287 : Int) * (28793673287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829075621358497384369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P06AtanDown ^ 2) = (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) := pow_two q11EdgeS003G029082P06AtanDown
  have hBridge8 : (q11EdgeS003G029082P06AtanDown ^ 2) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P06AtanDown ^ 2)) = N3.frac (-829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P06AtanH3 = N3.frac (9023790584759613866929633634503107479556570247135) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8571033953bd83cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P06AtanH4 = N3.frac (3317084323348003753982663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_142c155a9615e5f1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-829075621358497384369 : Int) * (3317084323348003753982663 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2750113746478277065095181132699100652073194647 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P06AtanDown ^ 2)) * q11EdgeS003G029082P06AtanH4) = N3.frac (-2750113746478277065095181132699100652073194647) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2750113746478277065095181132699100652073194647 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9023790584759613866929633634503107479556570247135 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082P06AtanDown ^ 2)) * q11EdgeS003G029082P06AtanH4)) = N3.frac (9023790584759613866929633634503107479556570247135) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9023790584759613866929633634503107479556570247135 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9023790584759613866929633634503107479556570247135 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082P06AtanDown ^ 2)) * q11EdgeS003G029082P06AtanH4)) = q11EdgeS003G029082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P06AtanDown ^ 2) 3 2 q11EdgeS003G029082P06AtanH4 q11EdgeS003G029082P06AtanH3 q11EdgeS003G029082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c1637e8eeb7158ac : q11EdgeS003G029082P06AtanH2 = N3.frac (19094233849373100142148269110558170323459534474532826110063509621291484437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G029082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P06AtanH2_exact : hsum (-q11EdgeS003G029082P06AtanDown ^ 2) 2 4 = q11EdgeS003G029082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G029082P06AtanDown = N3.frac (28793673287) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28793673287 : Int) * (28793673287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829075621358497384369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P06AtanDown ^ 2) = (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) := pow_two q11EdgeS003G029082P06AtanDown
  have hBridge8 : (q11EdgeS003G029082P06AtanDown ^ 2) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P06AtanDown ^ 2)) = N3.frac (-829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P06AtanH2 = N3.frac (19094233849373100142148269110558170323459534474532826110063509621291484437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c1637e8eeb7158ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P06AtanH3 = N3.frac (9023790584759613866929633634503107479556570247135) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8571033953bd83cf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-829075621358497384369 : Int) * (9023790584759613866929633634503107479556570247135 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-7481404786068535324174827934748846146987919264697084169401505416032815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P06AtanDown ^ 2)) * q11EdgeS003G029082P06AtanH3) = N3.frac (-7481404786068535324174827934748846146987919264697084169401505416032815) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-7481404786068535324174827934748846146987919264697084169401505416032815 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19094233849373100142148269110558170323459534474532826110063509621291484437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082P06AtanDown ^ 2)) * q11EdgeS003G029082P06AtanH3)) = N3.frac (19094233849373100142148269110558170323459534474532826110063509621291484437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19094233849373100142148269110558170323459534474532826110063509621291484437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19094233849373100142148269110558170323459534474532826110063509621291484437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082P06AtanDown ^ 2)) * q11EdgeS003G029082P06AtanH3)) = q11EdgeS003G029082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P06AtanDown ^ 2) 2 3 q11EdgeS003G029082P06AtanH3 q11EdgeS003G029082P06AtanH2 q11EdgeS003G029082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1cbfaeba486619ae : q11EdgeS003G029082P06AtanH1 = N3.frac (9621142195928260079453087295163898965268908987670877636129083809449256414035051483249513207605627) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G029082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P06AtanH1_exact : hsum (-q11EdgeS003G029082P06AtanDown ^ 2) 1 5 = q11EdgeS003G029082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G029082P06AtanDown = N3.frac (28793673287) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28793673287 : Int) * (28793673287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829075621358497384369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P06AtanDown ^ 2) = (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) := pow_two q11EdgeS003G029082P06AtanDown
  have hBridge8 : (q11EdgeS003G029082P06AtanDown ^ 2) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P06AtanDown ^ 2)) = N3.frac (-829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P06AtanH1 = N3.frac (9621142195928260079453087295163898965268908987670877636129083809449256414035051483249513207605627) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1cbfaeba486619ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P06AtanH2 = N3.frac (19094233849373100142148269110558170323459534474532826110063509621291484437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c1637e8eeb7158ac
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-829075621358497384369 : Int) * (19094233849373100142148269110558170323459534474532826110063509621291484437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-15830563793033456352577043218259989286261806555426853280420319592398989389322873299397770565253 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P06AtanDown ^ 2)) * q11EdgeS003G029082P06AtanH2) = N3.frac (-15830563793033456352577043218259989286261806555426853280420319592398989389322873299397770565253) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-15830563793033456352577043218259989286261806555426853280420319592398989389322873299397770565253 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9621142195928260079453087295163898965268908987670877636129083809449256414035051483249513207605627 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082P06AtanDown ^ 2)) * q11EdgeS003G029082P06AtanH2)) = N3.frac (9621142195928260079453087295163898965268908987670877636129083809449256414035051483249513207605627) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9621142195928260079453087295163898965268908987670877636129083809449256414035051483249513207605627 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9621142195928260079453087295163898965268908987670877636129083809449256414035051483249513207605627 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082P06AtanDown ^ 2)) * q11EdgeS003G029082P06AtanH2)) = q11EdgeS003G029082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P06AtanDown ^ 2) 1 4 q11EdgeS003G029082P06AtanH2 q11EdgeS003G029082P06AtanH1 q11EdgeS003G029082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_416b26b3d94ddf3b : q11EdgeS003G029082P06AtanH0 = N3.frac (8729812239668172029906295356757789485667713319625267049417626487828064137838031136932122060964906351075639319573653271797) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G029082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P06AtanH0_exact : hsum (-q11EdgeS003G029082P06AtanDown ^ 2) 0 6 = q11EdgeS003G029082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G029082P06AtanDown = N3.frac (28793673287) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28793673287 : Int) * (28793673287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829075621358497384369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P06AtanDown ^ 2) = (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) := pow_two q11EdgeS003G029082P06AtanDown
  have hBridge8 : (q11EdgeS003G029082P06AtanDown ^ 2) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P06AtanDown ^ 2)) = N3.frac (-829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P06AtanH0 = N3.frac (8729812239668172029906295356757789485667713319625267049417626487828064137838031136932122060964906351075639319573653271797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_416b26b3d94ddf3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P06AtanH1 = N3.frac (9621142195928260079453087295163898965268908987670877636129083809449256414035051483249513207605627) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1cbfaeba486619ae
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-829075621358497384369 : Int) * (9621142195928260079453087295163898965268908987670877636129083809449256414035051483249513207605627 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-7976654444267680208704575850058311746769660993150403666587057497467122209190288255105623718372541429638503556786244363 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P06AtanDown ^ 2)) * q11EdgeS003G029082P06AtanH1) = N3.frac (-7976654444267680208704575850058311746769660993150403666587057497467122209190288255105623718372541429638503556786244363) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-7976654444267680208704575850058311746769660993150403666587057497467122209190288255105623718372541429638503556786244363 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8729812239668172029906295356757789485667713319625267049417626487828064137838031136932122060964906351075639319573653271797 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082P06AtanDown ^ 2)) * q11EdgeS003G029082P06AtanH1)) = N3.frac (8729812239668172029906295356757789485667713319625267049417626487828064137838031136932122060964906351075639319573653271797) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8729812239668172029906295356757789485667713319625267049417626487828064137838031136932122060964906351075639319573653271797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8729812239668172029906295356757789485667713319625267049417626487828064137838031136932122060964906351075639319573653271797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082P06AtanDown ^ 2)) * q11EdgeS003G029082P06AtanH1)) = q11EdgeS003G029082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P06AtanDown ^ 2) 0 5 q11EdgeS003G029082P06AtanH1 q11EdgeS003G029082P06AtanH0 q11EdgeS003G029082P06AtanH1_exact hBridge33
theorem q11EdgeS003G029082P06AtanP0_exact : (q11EdgeS003G029082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G029082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G029082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_885ab2206b5871d2 : q11EdgeS003G029082P06AtanP1 = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G029082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P06AtanP1_exact : (q11EdgeS003G029082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G029082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G029082P06AtanP1 = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_885ab2206b5871d2
  have hBridge2 : q11EdgeS003G029082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082P06AtanDown = N3.frac (28793673287) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28793673287 : Int) * (28793673287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829075621358497384369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P06AtanDown ^ 2) = (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) := pow_two q11EdgeS003G029082P06AtanDown
  have hBridge10 : (q11EdgeS003G029082P06AtanDown ^ 2) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (829075621358497384369 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829075621358497384369 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P06AtanP0 * (q11EdgeS003G029082P06AtanDown ^ 2)) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (829075621358497384369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (829075621358497384369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P06AtanP0 * (q11EdgeS003G029082P06AtanDown ^ 2)) = q11EdgeS003G029082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P06AtanDown ^ 2) 0 q11EdgeS003G029082P06AtanP0 q11EdgeS003G029082P06AtanP1 q11EdgeS003G029082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bef58c7ed47b8b8d : q11EdgeS003G029082P06AtanP2 = N3.frac (687366385930978524273729110897414525528161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G029082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P06AtanP2_exact : (q11EdgeS003G029082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G029082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G029082P06AtanP2 = N3.frac (687366385930978524273729110897414525528161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bef58c7ed47b8b8d
  have hBridge2 : q11EdgeS003G029082P06AtanP1 = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_885ab2206b5871d2
  have hBridge3 : q11EdgeS003G029082P06AtanDown = N3.frac (28793673287) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28793673287 : Int) * (28793673287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829075621358497384369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P06AtanDown ^ 2) = (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) := pow_two q11EdgeS003G029082P06AtanDown
  have hBridge10 : (q11EdgeS003G029082P06AtanDown ^ 2) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (829075621358497384369 : Int) * (829075621358497384369 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (687366385930978524273729110897414525528161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P06AtanP1 * (q11EdgeS003G029082P06AtanDown ^ 2)) = N3.frac (687366385930978524273729110897414525528161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (687366385930978524273729110897414525528161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (687366385930978524273729110897414525528161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P06AtanP1 * (q11EdgeS003G029082P06AtanDown ^ 2)) = q11EdgeS003G029082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P06AtanDown ^ 2) 1 q11EdgeS003G029082P06AtanP1 q11EdgeS003G029082P06AtanP2 q11EdgeS003G029082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_29895f2bd6143ce1 : q11EdgeS003G029082P06AtanP3 = N3.frac (569878713516670734609333938523895276685055475749573896750715409) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G029082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P06AtanP3_exact : (q11EdgeS003G029082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G029082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G029082P06AtanP3 = N3.frac (569878713516670734609333938523895276685055475749573896750715409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_29895f2bd6143ce1
  have hBridge2 : q11EdgeS003G029082P06AtanP2 = N3.frac (687366385930978524273729110897414525528161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bef58c7ed47b8b8d
  have hBridge3 : q11EdgeS003G029082P06AtanDown = N3.frac (28793673287) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28793673287 : Int) * (28793673287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829075621358497384369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P06AtanDown ^ 2) = (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) := pow_two q11EdgeS003G029082P06AtanDown
  have hBridge10 : (q11EdgeS003G029082P06AtanDown ^ 2) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (687366385930978524273729110897414525528161 : Int) * (829075621358497384369 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (569878713516670734609333938523895276685055475749573896750715409 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P06AtanP2 * (q11EdgeS003G029082P06AtanDown ^ 2)) = N3.frac (569878713516670734609333938523895276685055475749573896750715409) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (569878713516670734609333938523895276685055475749573896750715409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (569878713516670734609333938523895276685055475749573896750715409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P06AtanP2 * (q11EdgeS003G029082P06AtanDown ^ 2)) = q11EdgeS003G029082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P06AtanDown ^ 2) 2 q11EdgeS003G029082P06AtanP2 q11EdgeS003G029082P06AtanP3 q11EdgeS003G029082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_73c61f5dc52938d6 : q11EdgeS003G029082P06AtanP4 = N3.frac (472472548507814911352056871512530279870706691473394355981872411562354331156004041921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G029082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P06AtanP4_exact : (q11EdgeS003G029082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G029082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G029082P06AtanP4 = N3.frac (472472548507814911352056871512530279870706691473394355981872411562354331156004041921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_73c61f5dc52938d6
  have hBridge2 : q11EdgeS003G029082P06AtanP3 = N3.frac (569878713516670734609333938523895276685055475749573896750715409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_29895f2bd6143ce1
  have hBridge3 : q11EdgeS003G029082P06AtanDown = N3.frac (28793673287) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28793673287 : Int) * (28793673287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829075621358497384369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P06AtanDown ^ 2) = (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) := pow_two q11EdgeS003G029082P06AtanDown
  have hBridge10 : (q11EdgeS003G029082P06AtanDown ^ 2) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (569878713516670734609333938523895276685055475749573896750715409 : Int) * (829075621358497384369 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (472472548507814911352056871512530279870706691473394355981872411562354331156004041921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P06AtanP3 * (q11EdgeS003G029082P06AtanDown ^ 2)) = N3.frac (472472548507814911352056871512530279870706691473394355981872411562354331156004041921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (472472548507814911352056871512530279870706691473394355981872411562354331156004041921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (472472548507814911352056871512530279870706691473394355981872411562354331156004041921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P06AtanP3 * (q11EdgeS003G029082P06AtanDown ^ 2)) = q11EdgeS003G029082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P06AtanDown ^ 2) 3 q11EdgeS003G029082P06AtanP3 q11EdgeS003G029082P06AtanP4 q11EdgeS003G029082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1929b4f29228c1ba : q11EdgeS003G029082P06AtanP5 = N3.frac (391715471728949443808473620051856244810485164084719711060363685732375025649389999401169001059670326132849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G029082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P06AtanP5_exact : (q11EdgeS003G029082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G029082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G029082P06AtanP5 = N3.frac (391715471728949443808473620051856244810485164084719711060363685732375025649389999401169001059670326132849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1929b4f29228c1ba
  have hBridge2 : q11EdgeS003G029082P06AtanP4 = N3.frac (472472548507814911352056871512530279870706691473394355981872411562354331156004041921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_73c61f5dc52938d6
  have hBridge3 : q11EdgeS003G029082P06AtanDown = N3.frac (28793673287) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28793673287 : Int) * (28793673287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829075621358497384369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P06AtanDown ^ 2) = (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) := pow_two q11EdgeS003G029082P06AtanDown
  have hBridge10 : (q11EdgeS003G029082P06AtanDown ^ 2) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (472472548507814911352056871512530279870706691473394355981872411562354331156004041921 : Int) * (829075621358497384369 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (391715471728949443808473620051856244810485164084719711060363685732375025649389999401169001059670326132849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P06AtanP4 * (q11EdgeS003G029082P06AtanDown ^ 2)) = N3.frac (391715471728949443808473620051856244810485164084719711060363685732375025649389999401169001059670326132849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (391715471728949443808473620051856244810485164084719711060363685732375025649389999401169001059670326132849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (391715471728949443808473620051856244810485164084719711060363685732375025649389999401169001059670326132849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P06AtanP4 * (q11EdgeS003G029082P06AtanDown ^ 2)) = q11EdgeS003G029082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P06AtanDown ^ 2) 4 q11EdgeS003G029082P06AtanP4 q11EdgeS003G029082P06AtanP5 q11EdgeS003G029082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_926a2ac70c86ff2a : q11EdgeS003G029082P06AtanP6 = N3.frac (324761748119415675834812213348185902955908188632583352488563387570055485000087712862199418125201396894680714386300553310037281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G029082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P06AtanP6_exact : (q11EdgeS003G029082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G029082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G029082P06AtanP6 = N3.frac (324761748119415675834812213348185902955908188632583352488563387570055485000087712862199418125201396894680714386300553310037281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_926a2ac70c86ff2a
  have hBridge2 : q11EdgeS003G029082P06AtanP5 = N3.frac (391715471728949443808473620051856244810485164084719711060363685732375025649389999401169001059670326132849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1929b4f29228c1ba
  have hBridge3 : q11EdgeS003G029082P06AtanDown = N3.frac (28793673287) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28793673287 : Int) * (28793673287 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (829075621358497384369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P06AtanDown ^ 2) = (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanDown) := pow_two q11EdgeS003G029082P06AtanDown
  have hBridge10 : (q11EdgeS003G029082P06AtanDown ^ 2) = N3.frac (829075621358497384369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (391715471728949443808473620051856244810485164084719711060363685732375025649389999401169001059670326132849 : Int) * (829075621358497384369 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (324761748119415675834812213348185902955908188632583352488563387570055485000087712862199418125201396894680714386300553310037281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P06AtanP5 * (q11EdgeS003G029082P06AtanDown ^ 2)) = N3.frac (324761748119415675834812213348185902955908188632583352488563387570055485000087712862199418125201396894680714386300553310037281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (324761748119415675834812213348185902955908188632583352488563387570055485000087712862199418125201396894680714386300553310037281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (324761748119415675834812213348185902955908188632583352488563387570055485000087712862199418125201396894680714386300553310037281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P06AtanP5 * (q11EdgeS003G029082P06AtanDown ^ 2)) = q11EdgeS003G029082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P06AtanDown ^ 2) 5 q11EdgeS003G029082P06AtanP5 q11EdgeS003G029082P06AtanP6 q11EdgeS003G029082P06AtanP5_exact hBridge19
def q11EdgeS003G029082P06AtanSeries : QI := ⟨((987608887867486621052136249031102652553668828820341699686432480129129653385113691614985015632249501806278177543736113705027754762278001552895718405425528353 : Rat) / (45045 * 2 ^ 507)), ((987608887884652111080852131112612186898659849019511088740901081592318216233192626746563580889180071656395065918907020896393453078271070166271814923703353823 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G029082P06AtanShifted : QI := ⟨((535129014899777087142908544197658820045154297234743464025372525675646223456164387406643932072204682236476324026083632609933274761949611607257428326093870165378969881033297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((535129014901414115843399786734611415969711555597697678620236212575782702388478430376214711305455014360542144253728449723584005956612059548410030092344655401518488521786799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G029082P06AtanPositive : QI := ⟨((2292187022508314513303691110221613981604682098446726950028174715973120758815708783076984256919628890850233835482337601840164677571187268504214942073013614147246760468953681 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2292187022509951542013181979219301545213244735831507287902554921486783229779411672462319827831287948885232083768382098687632650629040997170380372899390705995330076932294063 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G029082P06AtanValue : QI := ⟨((700108580973 : Rat) / 549755813888), ((350054290487 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_3541bc2c5b571e9d : q11EdgeS003G029082P06AtanSeries.lo = N3.frac (987608887867486621052136249031102652553668828820341699686432480129129653385113691614985015632249501806278177543736113705027754762278001552895718405425528353) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b10acbac16ea8a34 : q11EdgeS003G029082P06AtanSeries.hi = N3.frac (987608887884652111080852131112612186898659849019511088740901081592318216233192626746563580889180071656395065918907020896393453078271070166271814923703353823) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P06AtanSeries_exact : atser q11EdgeS003G029082P06AtanRatio = q11EdgeS003G029082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G029082P06AtanRatio q11EdgeS003G029082P06AtanDown q11EdgeS003G029082P06AtanUp q11EdgeS003G029082P06AtanH0 q11EdgeS003G029082P06AtanP6 q11EdgeS003G029082P06AtanSeries
    q11EdgeS003G029082P06AtanDown_exact q11EdgeS003G029082P06AtanUp_exact q11EdgeS003G029082P06AtanH0_exact q11EdgeS003G029082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P06AtanDown = N3.frac (28793673287) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G029082P06AtanUp = N3.frac (57587346575) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G029082P06AtanH0 = N3.frac (8729812239668172029906295356757789485667713319625267049417626487828064137838031136932122060964906351075639319573653271797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_416b26b3d94ddf3b
  have hBridge7 : q11EdgeS003G029082P06AtanP6 = N3.frac (324761748119415675834812213348185902955908188632583352488563387570055485000087712862199418125201396894680714386300553310037281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_926a2ac70c86ff2a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (28793673287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28793673287 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G029082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (28793673287 : Int) * (8729812239668172029906295356757789485667713319625267049417626487828064137838031136932122060964906351075639319573653271797 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (251363361485859086721633461727008898042639906369668144691057620709518561014589603080156682119028609445423279592454756441141429386739 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanH0) = N3.frac (251363361485859086721633461727008898042639906369668144691057620709518561014589603080156682119028609445423279592454756441141429386739) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28793673287 : Int) * (324761748119415675834812213348185902955908188632583352488563387570055485000087712862199418125201396894680714386300553310037281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (9351083671465441631333883852145005263851507949854572334350852585682134459554854770497237697738555083261452838218898840596539886903812647 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanP6) = N3.frac (9351083671465441631333883852145005263851507949854572334350852585682134459554854770497237697738555083261452838218898840596539886903812647) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9351083671465441631333883852145005263851507949854572334350852585682134459554854770497237697738555083261452838218898840596539886903812647 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (9351083671465441631333883852145005263851507949854572334350852585682134459554854770497237697738555083261452838218898840596539886903812647 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanP6) / (13 : Rat)) = N3.frac (9351083671465441631333883852145005263851507949854572334350852585682134459554854770497237697738555083261452838218898840596539886903812647) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((251363361485859086721633461727008898042639906369668144691057620709518561014589603080156682119028609445423279592454756441141429386739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (9351083671465441631333883852145005263851507949854572334350852585682134459554854770497237697738555083261452838218898840596539886903812647 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (987608887867486621052136249031102652553668828820341699686432480129129653385113691614985015632249501806278177543736113705027754762278001552895718405425528353 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanH0) - ((q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanP6) / (13 : Rat))) = N3.frac (987608887867486621052136249031102652553668828820341699686432480129129653385113691614985015632249501806278177543736113705027754762278001552895718405425528353) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((251363361485859086721633461727008898042639906369668144691057620709518561014589603080156682119028609445423279592454756441141429386739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (9351083671465441631333883852145005263851507949854572334350852585682134459554854770497237697738555083261452838218898840596539886903812647 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (987608887867486685855146092286613157697483924185228178177382572621315930436522110392176820347393061352135422871922840706895923619246966886917134648847172063 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanH0) + ((q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanP6) / (13 : Rat))) = N3.frac (987608887867486685855146092286613157697483924185228178177382572621315930436522110392176820347393061352135422871922840706895923619246966886917134648847172063) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((57587346575 : Int) * 549755813888 - (28793673287 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G029082P06AtanUp - q11EdgeS003G029082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((987608887867486685855146092286613157697483924185228178177382572621315930436522110392176820347393061352135422871922840706895923619246966886917134648847172063 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (987608887884652111080852131112612186898659849019511088740901081592318216233192626746563580889180071656395065918907020896393453078271070166271814923703353823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanH0) + ((q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G029082P06AtanUp - q11EdgeS003G029082P06AtanDown)) = N3.frac (987608887884652111080852131112612186898659849019511088740901081592318216233192626746563580889180071656395065918907020896393453078271070166271814923703353823) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G029082P06AtanSeries.lo = N3.frac (987608887867486621052136249031102652553668828820341699686432480129129653385113691614985015632249501806278177543736113705027754762278001552895718405425528353) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3541bc2c5b571e9d
  have hBridge52 : q11EdgeS003G029082P06AtanSeries.hi = N3.frac (987608887884652111080852131112612186898659849019511088740901081592318216233192626746563580889180071656395065918907020896393453078271070166271814923703353823) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b10acbac16ea8a34
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (987608887867486621052136249031102652553668828820341699686432480129129653385113691614985015632249501806278177543736113705027754762278001552895718405425528353 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (987608887867486621052136249031102652553668828820341699686432480129129653385113691614985015632249501806278177543736113705027754762278001552895718405425528353 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanH0) - ((q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanP6) / (13 : Rat))) = q11EdgeS003G029082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (987608887884652111080852131112612186898659849019511088740901081592318216233192626746563580889180071656395065918907020896393453078271070166271814923703353823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (987608887884652111080852131112612186898659849019511088740901081592318216233192626746563580889180071656395065918907020896393453078271070166271814923703353823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanH0) + ((q11EdgeS003G029082P06AtanDown * q11EdgeS003G029082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G029082P06AtanUp - q11EdgeS003G029082P06AtanDown)) = q11EdgeS003G029082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_05f1316c5ed838bf : q11EdgeS003G029082P06AtanShifted.lo = N3.frac (535129014899777087142908544197658820045154297234743464025372525675646223456164387406643932072204682236476324026083632609933274761949611607257428326093870165378969881033297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dcc6aa231323fa91 : q11EdgeS003G029082P06AtanShifted.hi = N3.frac (535129014901414115843399786734611415969711555597697678620236212575782702388478430376214711305455014360542144253728449723584005956612059548410030092344655401518488521786799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P06AtanShifted_exact : atanS q11EdgeS003G029082P06AtanReduced = q11EdgeS003G029082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G029082P06AtanReduced q11EdgeS003G029082P06AtanRatio q11EdgeS003G029082P06AtanIndex q11EdgeS003G029082P06AtanSeries q11EdgeS003G029082P06AtanShifted
    q11EdgeS003G029082P06AtanIndex_exact q11EdgeS003G029082P06AtanRatio_exact q11EdgeS003G029082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G029082P06AtanSeries.lo = N3.frac (987608887867486621052136249031102652553668828820341699686432480129129653385113691614985015632249501806278177543736113705027754762278001552895718405425528353) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3541bc2c5b571e9d
  have hBridge9 : q11EdgeS003G029082P06AtanSeries.hi = N3.frac (987608887884652111080852131112612186898659849019511088740901081592318216233192626746563580889180071656395065918907020896393453078271070166271814923703353823) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b10acbac16ea8a34
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (987608887867486621052136249031102652553668828820341699686432480129129653385113691614985015632249501806278177543736113705027754762278001552895718405425528353 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (535129014899777087142908544197658820045154297234743464025372525675646223456164387406643932072204682236476324026083632609933274761949611607257428326093870165378969881033297 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G029082P06AtanSeries.lo) = N3.frac (535129014899777087142908544197658820045154297234743464025372525675646223456164387406643932072204682236476324026083632609933274761949611607257428326093870165378969881033297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (987608887884652111080852131112612186898659849019511088740901081592318216233192626746563580889180071656395065918907020896393453078271070166271814923703353823 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (535129014901414115843399786734611415969711555597697678620236212575782702388478430376214711305455014360542144253728449723584005956612059548410030092344655401518488521786799 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G029082P06AtanSeries.hi) = N3.frac (535129014901414115843399786734611415969711555597697678620236212575782702388478430376214711305455014360542144253728449723584005956612059548410030092344655401518488521786799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G029082P06AtanShifted.lo = N3.frac (535129014899777087142908544197658820045154297234743464025372525675646223456164387406643932072204682236476324026083632609933274761949611607257428326093870165378969881033297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05f1316c5ed838bf
  have hBridge21 : q11EdgeS003G029082P06AtanShifted.hi = N3.frac (535129014901414115843399786734611415969711555597697678620236212575782702388478430376214711305455014360542144253728449723584005956612059548410030092344655401518488521786799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dcc6aa231323fa91
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (535129014899777087142908544197658820045154297234743464025372525675646223456164387406643932072204682236476324026083632609933274761949611607257428326093870165378969881033297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (535129014899777087142908544197658820045154297234743464025372525675646223456164387406643932072204682236476324026083632609933274761949611607257428326093870165378969881033297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G029082P06AtanSeries.lo) = q11EdgeS003G029082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (535129014901414115843399786734611415969711555597697678620236212575782702388478430376214711305455014360542144253728449723584005956612059548410030092344655401518488521786799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (535129014901414115843399786734611415969711555597697678620236212575782702388478430376214711305455014360542144253728449723584005956612059548410030092344655401518488521786799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G029082P06AtanSeries.hi) = q11EdgeS003G029082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G029082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d63cd7fbc61cb743 : q11EdgeS003G029082P06AtanPositive.lo = N3.frac (2292187022508314513303691110221613981604682098446726950028174715973120758815708783076984256919628890850233835482337601840164677571187268504214942073013614147246760468953681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4d9ff4122a9d6d3 : q11EdgeS003G029082P06AtanPositive.hi = N3.frac (2292187022509951542013181979219301545213244735831507287902554921486783229779411672462319827831287948885232083768382098687632650629040997170380372899390705995330076932294063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P06AtanPositive_exact : atanP q11EdgeS003G029082P06AtanMagnitude = q11EdgeS003G029082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G029082P06AtanMagnitude q11EdgeS003G029082P06AtanReduced q11EdgeS003G029082P06AtanShifted q11EdgeS003G029082P06AtanPositive
    q11EdgeS003G029082P06AtanReduced_exact q11EdgeS003G029082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P06AtanMagnitude = N3.frac (6839377630426733527929) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (1 : Int) * 2095497579050000000000 < (6839377630426733527929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4743880051376733527928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G029082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G029082P06AtanShifted.lo = N3.frac (535129014899777087142908544197658820045154297234743464025372525675646223456164387406643932072204682236476324026083632609933274761949611607257428326093870165378969881033297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05f1316c5ed838bf
  have hBridge24 : q11EdgeS003G029082P06AtanShifted.hi = N3.frac (535129014901414115843399786734611415969711555597697678620236212575782702388478430376214711305455014360542144253728449723584005956612059548410030092344655401518488521786799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dcc6aa231323fa91
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (535129014901414115843399786734611415969711555597697678620236212575782702388478430376214711305455014360542144253728449723584005956612059548410030092344655401518488521786799 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2292187022508314513303691110221613981604682098446726950028174715973120758815708783076984256919628890850233835482337601840164677571187268504214942073013614147246760468953681 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082P06AtanShifted.hi) = N3.frac (2292187022508314513303691110221613981604682098446726950028174715973120758815708783076984256919628890850233835482337601840164677571187268504214942073013614147246760468953681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (535129014899777087142908544197658820045154297234743464025372525675646223456164387406643932072204682236476324026083632609933274761949611607257428326093870165378969881033297 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2292187022509951542013181979219301545213244735831507287902554921486783229779411672462319827831287948885232083768382098687632650629040997170380372899390705995330076932294063 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082P06AtanShifted.lo) = N3.frac (2292187022509951542013181979219301545213244735831507287902554921486783229779411672462319827831287948885232083768382098687632650629040997170380372899390705995330076932294063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G029082P06AtanPositive.lo = N3.frac (2292187022508314513303691110221613981604682098446726950028174715973120758815708783076984256919628890850233835482337601840164677571187268504214942073013614147246760468953681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d63cd7fbc61cb743
  have hBridge46 : q11EdgeS003G029082P06AtanPositive.hi = N3.frac (2292187022509951542013181979219301545213244735831507287902554921486783229779411672462319827831287948885232083768382098687632650629040997170380372899390705995330076932294063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4d9ff4122a9d6d3
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2292187022508314513303691110221613981604682098446726950028174715973120758815708783076984256919628890850233835482337601840164677571187268504214942073013614147246760468953681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2292187022508314513303691110221613981604682098446726950028174715973120758815708783076984256919628890850233835482337601840164677571187268504214942073013614147246760468953681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082P06AtanShifted.hi) = q11EdgeS003G029082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2292187022509951542013181979219301545213244735831507287902554921486783229779411672462319827831287948885232083768382098687632650629040997170380372899390705995330076932294063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2292187022509951542013181979219301545213244735831507287902554921486783229779411672462319827831287948885232083768382098687632650629040997170380372899390705995330076932294063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082P06AtanShifted.lo) = q11EdgeS003G029082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G029082P06AtanValue_exact : atanI q11EdgeS003G029082P06AtanArgument = q11EdgeS003G029082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G029082P06AtanArgument q11EdgeS003G029082P06AtanMagnitude q11EdgeS003G029082P06AtanPositive q11EdgeS003G029082P06AtanValue
    q11EdgeS003G029082P06AtanMagnitude_exact q11EdgeS003G029082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P06AtanArgument = N3.frac (6839377630426733527929) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (0 : Int) * 2095497579050000000000 ≤ (6839377630426733527929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6839377630426733527929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G029082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082P06AtanPositive.lo = N3.frac (2292187022508314513303691110221613981604682098446726950028174715973120758815708783076984256919628890850233835482337601840164677571187268504214942073013614147246760468953681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d63cd7fbc61cb743
  have hBridge10 : q11EdgeS003G029082P06AtanPositive.hi = N3.frac (2292187022509951542013181979219301545213244735831507287902554921486783229779411672462319827831287948885232083768382098687632650629040997170380372899390705995330076932294063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4d9ff4122a9d6d3
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1400217161946 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2292187022508314513303691110221613981604682098446726950028174715973120758815708783076984256919628890850233835482337601840164677571187268504214942073013614147246760468953681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 251429860699349680983435266456180994638755985785815613522281985799441998635444144583212696395812537585542834764285410095984415804680955797640809874371751962030907857043456 rfl
  have hInt13 : (2292187022508314513303691110221613981604682098446726950028174715973120758815708783076984256919628890850233835482337601840164677571187268504214942073013614147246760468953681 : Int) * 1099511627776 < ((1400217161946 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1548495431447643855817640537909043661264547736919382792755487297353516337046301037603272915284123409177905537873970734906581396220580366591118754643004248037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G029082P06AtanPositive.lo) = N3.frac (1400217161946) 1099511627776 := root129_rdn_cert (1400217161946 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1400217161948 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2292187022509951542013181979219301545213244735831507287902554921486783229779411672462319827831287948885232083768382098687632650629040997170380372899390705995330076932294063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 251436669640706136038586105213202261330913207539660778684946359389782983458484639469254281511652541119481255252440705961484030426005777419086340040143142237953751030693887 rfl
  have hInt17 : (2292187022509951542013181979219301545213244735831507287902554921486783229779411672462319827831287948885232083768382098687632650629040997170380372899390705995330076932294063 : Int) * 1099511627776 ≤ (1400217161948 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1548488622506287400762489699152022394572390515165537627592822923763175352223260542717231330168283405643967117385815439041081781599255544969673224477232857762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G029082P06AtanPositive.hi) = N3.frac (1400217161948) 1099511627776 := root129_rup_cert (1400217161948 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G029082P06AtanValue.lo = N3.frac (700108580973) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G029082P06AtanValue.hi = N3.frac (350054290487) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1400217161946 : Int) * 549755813888 = (700108580973 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G029082P06AtanPositive.lo) = q11EdgeS003G029082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1400217161948 : Int) * 274877906944 = (350054290487 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G029082P06AtanPositive.hi) = q11EdgeS003G029082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G029082P06 : EV := ⟨⟨((-414227371577 : Rat) / 1099511627776), ((-207113685787 : Rat) / 549755813888)⟩, ⟨((178767481469 : Rat) / 549755813888), ((357534962939 : Rat) / 1099511627776)⟩, ⟨((700108580973 : Rat) / 549755813888), ((350054290487 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G029082P06AtU_exact : edge q11EdgeS003G029082P06U q11EdgeS003G029082Y = q11EdgeS003G029082P06 := by
  refine q11Edge082_exact q11EdgeS003G029082P06U q11EdgeS003G029082Y q11EdgeS003G029082P06LogArgument q11EdgeS003G029082P06AtanArgument q11EdgeS003G029082P06LogValue q11EdgeS003G029082P06AtanValue q11EdgeS003G029082P06
    q11EdgeS003G029082P06LogArgument_exact q11EdgeS003G029082P06AtanArgument_exact q11EdgeS003G029082P06LogValue_exact q11EdgeS003G029082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P06U = N3.frac (6839377630426733527929) (5167468587700631605000) := rfl
  have hBridge5 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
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
  have hInt17 : 0 < (5167468587700631605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5167468587700631604999 rfl
  have hInt18 : (0 : Int) * 5167468587700631605000 ≤ (6839377630426733527929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6839377630426733527929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G029082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1033493717540126321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033493717540126320 rfl
  have hInt22 : (0 : Int) * 1033493717540126321 ≤ (419099515810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419099515810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G029082P06LogValue.lo = N3.frac (178767481469) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G029082P06LogValue.hi = N3.frac (357534962939) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (178767481469 : Int) * (549755813888 : Int) = (178767481469 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P06LogValue.lo) = N3.frac (178767481469) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (357534962939 : Int) * (1099511627776 : Int) = (357534962939 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P06LogValue.hi) = N3.frac (357534962939) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G029082P06AtanValue.lo = N3.frac (700108580973) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G029082P06AtanValue.hi = N3.frac (350054290487) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((178767481469 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-370988332419 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P06LogValue.lo) - (1 : Rat)) = N3.frac (-370988332419) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6839377630426733527929 : Int) * (-370988332419 : Int) * (2840845899172034634498430730240000 : Int) = (-2537329301895825546883656472630251 : Int) * 5167468587700631605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2537329301895825546883656472630251) (2840845899172034634498430730240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (419099515810000000 : Int) * (700108580973 : Int) * (4438821717456304116403798016 : Int) = (2292305994532894364711953125 : Int) * 1033493717540126321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G029082Y * q11EdgeS003G029082P06AtanValue.lo) = N3.frac (2292305994532894364711953125) (4438821717456304116403798016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2537329301895825546883656472630251 : Int) * 4438821717456304116403798016 + (2292305994532894364711953125 : Int) * 2840845899172034634498430730240000) * (2840845899172034634498430730240000 : Int) = (-1070253465394773153468006472630251 : Int) * 2840845899172034634498430730240000 * 4438821717456304116403798016 := rfl
  have hBridge57 : ((q11EdgeS003G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P06AtanValue.lo)) = N3.frac (-1070253465394773153468006472630251) (2840845899172034634498430730240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((357534962939 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-741976664837 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P06LogValue.hi) - (1 : Rat)) = N3.frac (-741976664837) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5681691798344069268996861460480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6839377630426733527929 : Int) * (-741976664837 : Int) * (5681691798344069268996861460480000 : Int) = (-5074658603784811716136886211732573 : Int) * 5167468587700631605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P06LogValue.hi) - (1 : Rat))) = N3.frac (-5074658603784811716136886211732573) (5681691798344069268996861460480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2219410858728152058201899008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (419099515810000000 : Int) * (350054290487 : Int) * (2219410858728152058201899008 : Int) = (1146152997268084289839609375 : Int) * 1033493717540126321 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G029082Y * q11EdgeS003G029082P06AtanValue.hi) = N3.frac (1146152997268084289839609375) (2219410858728152058201899008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5681691798344069268996861460480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2219410858728152058201899008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5681691798344069268996861460480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5074658603784811716136886211732573 : Int) * 2219410858728152058201899008 + (1146152997268084289839609375 : Int) * 5681691798344069268996861460480000) * (5681691798344069268996861460480000 : Int) = (-2140506930778515934147486211732573 : Int) * 5681691798344069268996861460480000 * 2219410858728152058201899008 := rfl
  have hBridge77 : ((q11EdgeS003G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P06AtanValue.hi)) = N3.frac (-2140506930778515934147486211732573) (5681691798344069268996861460480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2840845899172034634498430730240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-414227371577 : Int) * 2840845899172034634498430730240000 ≤ (-1070253465394773153468006472630251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219150779622392859128661199028224 rfl
  have hInt80 : (-1070253465394773153468006472630251 : Int) * 1099511627776 < ((-414227371577 : Int)+1) * 2840845899172034634498430730240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2621695119549641775369769531211775 rfl
  have hBridge81 : (rdn ((q11EdgeS003G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P06AtanValue.lo))) = N3.frac (-414227371577) 1099511627776 := root129_rdn_cert (-414227371577 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5681691798344069268996861460480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-414227371574 : Int)-1) * 5681691798344069268996861460480000 < (-2140506930778515934147486211732573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1202941102245772178449009425252351 rfl
  have hInt84 : (-2140506930778515934147486211732573 : Int) * 1099511627776 ≤ (-414227371574 : Int) * 5681691798344069268996861460480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4478750696098297090547852035227648 rfl
  have hBridge85 : (rup ((q11EdgeS003G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P06AtanValue.hi))) = N3.frac (-414227371574) 1099511627776 := root129_rup_cert (-414227371574 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G029082P06.g.lo = N3.frac (-414227371577) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-414227371577 : Int) * 1099511627776 = (-414227371577 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P06AtanValue.lo))) = q11EdgeS003G029082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G029082P06.g.hi = N3.frac (-207113685787) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-414227371574 : Int) * 549755813888 = (-207113685787 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G029082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P06AtanValue.hi))) = q11EdgeS003G029082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G029082P06.l.lo = N3.frac (178767481469) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (178767481469 : Int) * 549755813888 = (178767481469 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P06LogValue.lo) = q11EdgeS003G029082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G029082P06.l.hi = N3.frac (357534962939) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (357534962939 : Int) * 1099511627776 = (357534962939 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P06LogValue.hi) = q11EdgeS003G029082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G029082P06.a.lo = N3.frac (700108580973) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (700108580973 : Int) * 549755813888 = (700108580973 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G029082P06AtanValue.lo = q11EdgeS003G029082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G029082P06.a.hi = N3.frac (350054290487) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (350054290487 : Int) * 274877906944 = (350054290487 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G029082P06AtanValue.hi = q11EdgeS003G029082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G029082P06_exact : edge (q11EdgeS003G029082X - pinnedEdge 6) q11EdgeS003G029082Y = q11EdgeS003G029082P06 := by
  rw [q11EdgeS003G029082P06U_exact]
  exact q11EdgeS003G029082P06AtU_exact

end Li2Lean.P0.Q11Data
end
