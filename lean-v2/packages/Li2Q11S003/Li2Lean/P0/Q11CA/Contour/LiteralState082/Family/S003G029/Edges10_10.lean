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
def q11EdgeS003G029082F01U : Rat := ((19758049099678312540429 : Rat) / 5167468587700631605000)
def q11EdgeS003G029082F01LogArgument : Rat := ((394771614329103387756889816949445243759504041 : Rat) / 26702731604872760189284668915924876025000000)
def q11EdgeS003G029082F01AtanArgument : Rat := ((19758049099678312540429 : Rat) / 2095497579050000000000)
theorem q11EdgeS003G029082F01U_exact : q11EdgeS003G029082X + frequencyEdge 1 = q11EdgeS003G029082F01U := by
  have hBridge1 : q11EdgeS003G029082X = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12006846218127365132929 : Int) * 2 + (3 : Int) * 5167468587700631605000) * (5167468587700631605000 : Int) = (19758049099678312540429 : Int) * 5167468587700631605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G029082X + frequencyEdge 1) = N3.frac (19758049099678312540429) (5167468587700631605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G029082F01U = N3.frac (19758049099678312540429) (5167468587700631605000) := rfl
  have hInt9 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19758049099678312540429 : Int) * 5167468587700631605000 = (19758049099678312540429 : Int) * 5167468587700631605000 := rfl
  have hBridge12 : (q11EdgeS003G029082X + frequencyEdge 1) = q11EdgeS003G029082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G029082F01LogArgument_exact : q11EdgeS003G029082F01U ^ 2 + q11EdgeS003G029082Y ^ 2 = q11EdgeS003G029082F01LogArgument := by
  have hBridge1 : q11EdgeS003G029082F01U = N3.frac (19758049099678312540429) (5167468587700631605000) := rfl
  have hInt2 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19758049099678312540429 : Int) * (19758049099678312540429 : Int) * (26702731604872760189284668915924876025000000 : Int) = (390380504225298976757987316949445243759504041 : Int) * 5167468587700631605000 * 5167468587700631605000 := rfl
  have hBridge6 : (q11EdgeS003G029082F01U * q11EdgeS003G029082F01U) = N3.frac (390380504225298976757987316949445243759504041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F01U ^ 2) = (q11EdgeS003G029082F01U * q11EdgeS003G029082F01U) := pow_two q11EdgeS003G029082F01U
  have hBridge8 : (q11EdgeS003G029082F01U ^ 2) = N3.frac (390380504225298976757987316949445243759504041) (26702731604872760189284668915924876025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((390380504225298976757987316949445243759504041 : Int) * 1068109264194910407571386756636995041 + (175644404152176439956100000000000000 : Int) * 26702731604872760189284668915924876025000000) * (26702731604872760189284668915924876025000000 : Int) = (394771614329103387756889816949445243759504041 : Int) * 26702731604872760189284668915924876025000000 * 1068109264194910407571386756636995041 := rfl
  have hBridge21 : ((q11EdgeS003G029082F01U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = N3.frac (394771614329103387756889816949445243759504041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G029082F01LogArgument = N3.frac (394771614329103387756889816949445243759504041) (26702731604872760189284668915924876025000000) := rfl
  have hInt23 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (394771614329103387756889816949445243759504041 : Int) * 26702731604872760189284668915924876025000000 = (394771614329103387756889816949445243759504041 : Int) * 26702731604872760189284668915924876025000000 := rfl
  have hBridge26 : ((q11EdgeS003G029082F01U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = q11EdgeS003G029082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G029082F01AtanArgument_exact : q11EdgeS003G029082F01U / q11EdgeS003G029082Y = q11EdgeS003G029082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G029082F01U = N3.frac (19758049099678312540429) (5167468587700631605000) := rfl
  have hBridge2 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (419099515810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19758049099678312540429 : Int) * 1033493717540126321 * (2095497579050000000000 : Int) = (19758049099678312540429 : Int) * 5167468587700631605000 * (419099515810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G029082F01U / q11EdgeS003G029082Y) = N3.frac (19758049099678312540429) (2095497579050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G029082F01AtanArgument = N3.frac (19758049099678312540429) (2095497579050000000000) := rfl
  have hInt10 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19758049099678312540429 : Int) * 2095497579050000000000 = (19758049099678312540429 : Int) * 2095497579050000000000 := rfl
  have hBridge13 : (q11EdgeS003G029082F01U / q11EdgeS003G029082Y) = q11EdgeS003G029082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G029082F01LogK : Int := 4
def q11EdgeS003G029082F01LogDown : Rat := ((1015944704397 : Rat) / 1099511627776)
def q11EdgeS003G029082F01LogUp : Rat := ((507972352199 : Rat) / 549755813888)
def q11EdgeS003G029082F01LogY : Rat := ((-83566923379 : Rat) / 2115456332173)
theorem q11EdgeS003G029082F01LogK_exact : logRed q11EdgeS003G029082F01LogArgument = q11EdgeS003G029082F01LogK := by
  have hBridge1 : q11EdgeS003G029082F01LogArgument = N3.frac (394771614329103387756889816949445243759504041) (26702731604872760189284668915924876025000000) := rfl
  have hInt2 : (26702731604872760189284668915924876025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9550555223523185038395501367900535607713561 : Int) * 394771614329103387756889816949445243759504041 + (-141194846996158624223813961614759723506253574 : Int) * 26702731604872760189284668915924876025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G029082F01LogArgument.num = (394771614329103387756889816949445243759504041 : Int) ∧ q11EdgeS003G029082F01LogArgument.den = (26702731604872760189284668915924876025000000 : Nat) := N3.canonical hInt2 (9550555223523185038395501367900535607713561) (-141194846996158624223813961614759723506253574) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 394771614329103387756889816949445243759504041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (394771614329103387756889816949445243759504041 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 394771614329103387756889816949445243759504041 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26702731604872760189284668915924876025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26702731604872760189284668915924876025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26702731604872760189284668915924876025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (427243705677964163028554702654798016400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (394771614329103387756889816949445243759504041 : Int) * 1 * (427243705677964163028554702654798016400000000 : Int) = (394771614329103387756889816949445243759504041 : Int) * 26702731604872760189284668915924876025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G029082F01LogArgument / pow2z (4 : Int)) = N3.frac (394771614329103387756889816949445243759504041) (427243705677964163028554702654798016400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (427243705677964163028554702654798016400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427243705677964163028554702654798016399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (394771614329103387756889816949445243759504041 : Int) * 3 ≤ (4 : Int) * 427243705677964163028554702654798016400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 524659979724546488843549359770856334321487877 rfl
  have hBridge42 : (q11EdgeS003G029082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (427243705677964163028554702654798016400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427243705677964163028554702654798016399999999 rfl
  have hInt45 : (2 : Int) * 427243705677964163028554702654798016400000000 ≤ (394771614329103387756889816949445243759504041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 329827431631381837213560045538739698478512123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G029082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G029082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G029082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 394771614329103387756889816949445243759504041 : Int) - (Nat.log2 26702731604872760189284668915924876025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G029082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G029082F01LogDown_exact : rdn (q11EdgeS003G029082F01LogArgument / pow2z q11EdgeS003G029082F01LogK) = q11EdgeS003G029082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G029082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G029082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F01LogArgument = N3.frac (394771614329103387756889816949445243759504041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (427243705677964163028554702654798016400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (394771614329103387756889816949445243759504041 : Int) * 1 * (427243705677964163028554702654798016400000000 : Int) = (394771614329103387756889816949445243759504041 : Int) * 26702731604872760189284668915924876025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F01LogArgument / pow2z q11EdgeS003G029082F01LogK) = N3.frac (394771614329103387756889816949445243759504041) (427243705677964163028554702654798016400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (427243705677964163028554702654798016400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1015944704397 : Int) * 427243705677964163028554702654798016400000000 ≤ (394771614329103387756889816949445243759504041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273579958369508334390212760953435879559842816 rfl
  have hInt18 : (394771614329103387756889816949445243759504041 : Int) * 1099511627776 < ((1015944704397 : Int)+1) * 427243705677964163028554702654798016400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153663747308455828638341941701362136840157183 rfl
  have hBridge19 : (rdn (q11EdgeS003G029082F01LogArgument / pow2z q11EdgeS003G029082F01LogK)) = N3.frac (1015944704397) 1099511627776 := root129_rdn_cert (1015944704397 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082F01LogDown = N3.frac (1015944704397) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1015944704397 : Int) * 1099511627776 = (1015944704397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G029082F01LogArgument / pow2z q11EdgeS003G029082F01LogK)) = q11EdgeS003G029082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082F01LogUp_exact : rup (q11EdgeS003G029082F01LogArgument / pow2z q11EdgeS003G029082F01LogK) = q11EdgeS003G029082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G029082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G029082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F01LogArgument = N3.frac (394771614329103387756889816949445243759504041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (427243705677964163028554702654798016400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (394771614329103387756889816949445243759504041 : Int) * 1 * (427243705677964163028554702654798016400000000 : Int) = (394771614329103387756889816949445243759504041 : Int) * 26702731604872760189284668915924876025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F01LogArgument / pow2z q11EdgeS003G029082F01LogK) = N3.frac (394771614329103387756889816949445243759504041) (427243705677964163028554702654798016400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (427243705677964163028554702654798016400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1015944704398 : Int)-1) * 427243705677964163028554702654798016400000000 < (394771614329103387756889816949445243759504041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273579958369508334390212760953435879559842815 rfl
  have hInt18 : (394771614329103387756889816949445243759504041 : Int) * 1099511627776 ≤ (1015944704398 : Int) * 427243705677964163028554702654798016400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153663747308455828638341941701362136840157184 rfl
  have hBridge19 : (rup (q11EdgeS003G029082F01LogArgument / pow2z q11EdgeS003G029082F01LogK)) = N3.frac (1015944704398) 1099511627776 := root129_rup_cert (1015944704398 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082F01LogUp = N3.frac (507972352199) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1015944704398 : Int) * 549755813888 = (507972352199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G029082F01LogArgument / pow2z q11EdgeS003G029082F01LogK)) = q11EdgeS003G029082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082F01LogY_exact : logCoordinate q11EdgeS003G029082F01LogDown = q11EdgeS003G029082F01LogY := by
  have hBridge1 : q11EdgeS003G029082F01LogDown = N3.frac (1015944704397) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1015944704397 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-83566923379 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G029082F01LogDown - (1 : Rat)) = N3.frac (-83566923379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1015944704397 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2115456332173 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G029082F01LogDown + (1 : Rat)) = N3.frac (2115456332173) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-83566923379 : Int) * 1099511627776 * (2115456332173 : Int) = (-83566923379 : Int) * 1099511627776 * (2115456332173 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G029082F01LogDown - (1 : Rat)) / (q11EdgeS003G029082F01LogDown + (1 : Rat))) = N3.frac (-83566923379) (2115456332173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G029082F01LogDown = ((q11EdgeS003G029082F01LogDown - (1 : Rat)) / (q11EdgeS003G029082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G029082F01LogDown = N3.frac (-83566923379) (2115456332173) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G029082F01LogY = N3.frac (-83566923379) (2115456332173) := rfl
  have hInt23 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-83566923379 : Int) * 2115456332173 = (-83566923379 : Int) * 2115456332173 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G029082F01LogDown = q11EdgeS003G029082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G029082F01LogH0 : Rat := ((6222572210294882329485586240131564263493217311781590025949927228745081604817048586455779830838569866048938526239676220161775052 : Rat) / 6219334110563563985949661826258591671728680970188175060719554426517657527955072760491549778429270135059224627140370803534448785)
def q11EdgeS003G029082F01LogH1 : Rat := ((463683235116270261811443626598558168831745301694298285428419905180397968391426475300606470546152811587 : Rat) / 1389747042271940367482045065134367191838186662721310535774674410288680158755043765872989853642064554665)
def q11EdgeS003G029082F01LogH2 : Rat := ((62178755017722608322243722456934960136658113891383317008403930333031046214752 : Rat) / 310547207654131510313727479452271539283150372703246582975330793408026687728385)
def q11EdgeS003G029082F01LogH3 : Rat := ((1985084123902717419288264979213281902161071080901215 : Rat) / 13878722565816024515270132500775349207286276529281413)
def q11EdgeS003G029082F01LogH4 : Rat := ((49289561302786548174919988 : Rat) / 443040393839753369375290971)
def q11EdgeS003G029082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082F01LogP1 : Rat := ((6983430683031656777641 : Rat) / 4475155493330842114901929)
def q11EdgeS003G029082F01LogP2 : Rat := ((48768304104707992313607137669176611717524881 : Rat) / 20027016689489212864747665946284775190889287921041)
def q11EdgeS003G029082F01LogP3 : Rat := ((340570071244236485637143652100640451909964181808023203260701985721 : Rat) / 89624013752996106872648623218548784785901983464140427987108454086010588089)
def q11EdgeS003G029082F01LogP4 : Rat := ((2378347485249278411723076107186924282623954458008943143082502983098451866358536854064161 : Rat) / 401081397481079471134789340587118958683459354320724541349112383921697015513721144552089423850523681)
def q11EdgeS003G029082F01LogP5 : Rat := ((16609024803400991581530004520208982919667623656892018600102110317278733617580488617602608827623175811924224201 : Rat) / 1794901619210263776608849011907241463702361030357337679861343268836264798832632831310692576747264108242200469593180607080649)
def q11EdgeS003G029082F01LogP6 : Rat := ((115987973427304315568116448582611513169095787870375072037492886032706242014604117264648129444257921193052635131450894084872487889841 : Rat) / 8032463841197235309610436068907903398744226600293009247077612363057531382299518441719984726307795666528223752247359266372821285725030075415628671921)
theorem q11EdgeS003G029082F01LogH6_exact : hsum (q11EdgeS003G029082F01LogY ^ 2) 6 0 = q11EdgeS003G029082F01LogH6 := by
  have hBridge1 : q11EdgeS003G029082F01LogY = N3.frac (-83566923379) (2115456332173) := rfl
  have hInt2 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83566923379 : Int) * (-83566923379 : Int) * (4475155493330842114901929 : Int) = (6983430683031656777641 : Int) * 2115456332173 * 2115456332173 := rfl
  have hBridge6 : (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) = N3.frac (6983430683031656777641) (4475155493330842114901929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F01LogY ^ 2) = (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) := pow_two q11EdgeS003G029082F01LogY
  have hBridge8 : (q11EdgeS003G029082F01LogY ^ 2) = N3.frac (6983430683031656777641) (4475155493330842114901929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G029082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G029082F01LogH5_exact : hsum (q11EdgeS003G029082F01LogY ^ 2) 5 1 = q11EdgeS003G029082F01LogH5 := by
  have hBridge1 : q11EdgeS003G029082F01LogY = N3.frac (-83566923379) (2115456332173) := rfl
  have hInt2 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83566923379 : Int) * (-83566923379 : Int) * (4475155493330842114901929 : Int) = (6983430683031656777641 : Int) * 2115456332173 * 2115456332173 := rfl
  have hBridge6 : (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) = N3.frac (6983430683031656777641) (4475155493330842114901929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F01LogY ^ 2) = (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) := pow_two q11EdgeS003G029082F01LogY
  have hBridge8 : (q11EdgeS003G029082F01LogY ^ 2) = N3.frac (6983430683031656777641) (4475155493330842114901929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6983430683031656777641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4475155493330842114901929 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G029082F01LogY ^ 2) * q11EdgeS003G029082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082F01LogY ^ 2) * q11EdgeS003G029082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082F01LogY ^ 2) * q11EdgeS003G029082F01LogH6)) = q11EdgeS003G029082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F01LogY ^ 2) 5 0 q11EdgeS003G029082F01LogH6 q11EdgeS003G029082F01LogH5 q11EdgeS003G029082F01LogH6_exact hBridge32
theorem q11EdgeS003G029082F01LogH4_exact : hsum (q11EdgeS003G029082F01LogY ^ 2) 4 2 = q11EdgeS003G029082F01LogH4 := by
  have hBridge1 : q11EdgeS003G029082F01LogY = N3.frac (-83566923379) (2115456332173) := rfl
  have hInt2 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83566923379 : Int) * (-83566923379 : Int) * (4475155493330842114901929 : Int) = (6983430683031656777641 : Int) * 2115456332173 * 2115456332173 := rfl
  have hBridge6 : (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) = N3.frac (6983430683031656777641) (4475155493330842114901929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F01LogY ^ 2) = (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) := pow_two q11EdgeS003G029082F01LogY
  have hBridge8 : (q11EdgeS003G029082F01LogY ^ 2) = N3.frac (6983430683031656777641) (4475155493330842114901929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F01LogH4 = N3.frac (49289561302786548174919988) (443040393839753369375290971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49226710426639263263921219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6983430683031656777641 : Int) * (1 : Int) * (49226710426639263263921219 : Int) = (6983430683031656777641 : Int) * 4475155493330842114901929 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G029082F01LogY ^ 2) * q11EdgeS003G029082F01LogH5) = N3.frac (6983430683031656777641) (49226710426639263263921219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49226710426639263263921219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (443040393839753369375290971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49226710426639263263921219 + (6983430683031656777641 : Int) * 9) * (443040393839753369375290971 : Int) = (49289561302786548174919988 : Int) * 9 * 49226710426639263263921219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082F01LogY ^ 2) * q11EdgeS003G029082F01LogH5)) = N3.frac (49289561302786548174919988) (443040393839753369375290971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (443040393839753369375290971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (443040393839753369375290971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49289561302786548174919988 : Int) * 443040393839753369375290971 = (49289561302786548174919988 : Int) * 443040393839753369375290971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082F01LogY ^ 2) * q11EdgeS003G029082F01LogH5)) = q11EdgeS003G029082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F01LogY ^ 2) 4 1 q11EdgeS003G029082F01LogH5 q11EdgeS003G029082F01LogH4 q11EdgeS003G029082F01LogH5_exact hBridge32
theorem q11EdgeS003G029082F01LogH3_exact : hsum (q11EdgeS003G029082F01LogY ^ 2) 3 3 = q11EdgeS003G029082F01LogH3 := by
  have hBridge1 : q11EdgeS003G029082F01LogY = N3.frac (-83566923379) (2115456332173) := rfl
  have hInt2 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83566923379 : Int) * (-83566923379 : Int) * (4475155493330842114901929 : Int) = (6983430683031656777641 : Int) * 2115456332173 * 2115456332173 := rfl
  have hBridge6 : (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) = N3.frac (6983430683031656777641) (4475155493330842114901929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F01LogY ^ 2) = (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) := pow_two q11EdgeS003G029082F01LogY
  have hBridge8 : (q11EdgeS003G029082F01LogY ^ 2) = N3.frac (6983430683031656777641) (4475155493330842114901929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F01LogH3 = N3.frac (1985084123902717419288264979213281902161071080901215) (13878722565816024515270132500775349207286276529281413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F01LogH4 = N3.frac (49289561302786548174919988) (443040393839753369375290971) := rfl
  have hInt19 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (443040393839753369375290971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1982674652259432073610018928682192743898039504183059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6983430683031656777641 : Int) * (49289561302786548174919988 : Int) * (1982674652259432073610018928682192743898039504183059 : Int) = (344210234755049382606578647298451180433082388308 : Int) * 4475155493330842114901929 * 443040393839753369375290971 := rfl
  have hBridge23 : ((q11EdgeS003G029082F01LogY ^ 2) * q11EdgeS003G029082F01LogH4) = N3.frac (344210234755049382606578647298451180433082388308) (1982674652259432073610018928682192743898039504183059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1982674652259432073610018928682192743898039504183059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13878722565816024515270132500775349207286276529281413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1982674652259432073610018928682192743898039504183059 + (344210234755049382606578647298451180433082388308 : Int) * 7) * (13878722565816024515270132500775349207286276529281413 : Int) = (1985084123902717419288264979213281902161071080901215 : Int) * 7 * 1982674652259432073610018928682192743898039504183059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082F01LogY ^ 2) * q11EdgeS003G029082F01LogH4)) = N3.frac (1985084123902717419288264979213281902161071080901215) (13878722565816024515270132500775349207286276529281413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13878722565816024515270132500775349207286276529281413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13878722565816024515270132500775349207286276529281413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1985084123902717419288264979213281902161071080901215 : Int) * 13878722565816024515270132500775349207286276529281413 = (1985084123902717419288264979213281902161071080901215 : Int) * 13878722565816024515270132500775349207286276529281413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082F01LogY ^ 2) * q11EdgeS003G029082F01LogH4)) = q11EdgeS003G029082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F01LogY ^ 2) 3 2 q11EdgeS003G029082F01LogH4 q11EdgeS003G029082F01LogH3 q11EdgeS003G029082F01LogH4_exact hBridge32
theorem q11EdgeS003G029082F01LogH2_exact : hsum (q11EdgeS003G029082F01LogY ^ 2) 2 4 = q11EdgeS003G029082F01LogH2 := by
  have hBridge1 : q11EdgeS003G029082F01LogY = N3.frac (-83566923379) (2115456332173) := rfl
  have hInt2 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83566923379 : Int) * (-83566923379 : Int) * (4475155493330842114901929 : Int) = (6983430683031656777641 : Int) * 2115456332173 * 2115456332173 := rfl
  have hBridge6 : (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) = N3.frac (6983430683031656777641) (4475155493330842114901929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F01LogY ^ 2) = (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) := pow_two q11EdgeS003G029082F01LogY
  have hBridge8 : (q11EdgeS003G029082F01LogY ^ 2) = N3.frac (6983430683031656777641) (4475155493330842114901929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F01LogH2 = N3.frac (62178755017722608322243722456934960136658113891383317008403930333031046214752) (310547207654131510313727479452271539283150372703246582975330793408026687728385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F01LogH3 = N3.frac (1985084123902717419288264979213281902161071080901215) (13878722565816024515270132500775349207286276529281413) := rfl
  have hInt19 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13878722565816024515270132500775349207286276529281413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62109441530826302062745495890454307856630074540649316595066158681605337545677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6983430683031656777641 : Int) * (1985084123902717419288264979213281902161071080901215 : Int) * (62109441530826302062745495890454307856630074540649316595066158681605337545677 : Int) = (13862697379261251899645313296130456005607870146800082667554330285141733815 : Int) * 4475155493330842114901929 * 13878722565816024515270132500775349207286276529281413 := rfl
  have hBridge23 : ((q11EdgeS003G029082F01LogY ^ 2) * q11EdgeS003G029082F01LogH3) = N3.frac (13862697379261251899645313296130456005607870146800082667554330285141733815) (62109441530826302062745495890454307856630074540649316595066158681605337545677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62109441530826302062745495890454307856630074540649316595066158681605337545677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (310547207654131510313727479452271539283150372703246582975330793408026687728385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62109441530826302062745495890454307856630074540649316595066158681605337545677 + (13862697379261251899645313296130456005607870146800082667554330285141733815 : Int) * 5) * (310547207654131510313727479452271539283150372703246582975330793408026687728385 : Int) = (62178755017722608322243722456934960136658113891383317008403930333031046214752 : Int) * 5 * 62109441530826302062745495890454307856630074540649316595066158681605337545677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082F01LogY ^ 2) * q11EdgeS003G029082F01LogH3)) = N3.frac (62178755017722608322243722456934960136658113891383317008403930333031046214752) (310547207654131510313727479452271539283150372703246582975330793408026687728385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (310547207654131510313727479452271539283150372703246582975330793408026687728385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (310547207654131510313727479452271539283150372703246582975330793408026687728385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62178755017722608322243722456934960136658113891383317008403930333031046214752 : Int) * 310547207654131510313727479452271539283150372703246582975330793408026687728385 = (62178755017722608322243722456934960136658113891383317008403930333031046214752 : Int) * 310547207654131510313727479452271539283150372703246582975330793408026687728385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082F01LogY ^ 2) * q11EdgeS003G029082F01LogH3)) = q11EdgeS003G029082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F01LogY ^ 2) 2 3 q11EdgeS003G029082F01LogH3 q11EdgeS003G029082F01LogH2 q11EdgeS003G029082F01LogH3_exact hBridge32
theorem q11EdgeS003G029082F01LogH1_exact : hsum (q11EdgeS003G029082F01LogY ^ 2) 1 5 = q11EdgeS003G029082F01LogH1 := by
  have hBridge1 : q11EdgeS003G029082F01LogY = N3.frac (-83566923379) (2115456332173) := rfl
  have hInt2 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83566923379 : Int) * (-83566923379 : Int) * (4475155493330842114901929 : Int) = (6983430683031656777641 : Int) * 2115456332173 * 2115456332173 := rfl
  have hBridge6 : (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) = N3.frac (6983430683031656777641) (4475155493330842114901929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F01LogY ^ 2) = (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) := pow_two q11EdgeS003G029082F01LogY
  have hBridge8 : (q11EdgeS003G029082F01LogY ^ 2) = N3.frac (6983430683031656777641) (4475155493330842114901929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F01LogH1 = N3.frac (463683235116270261811443626598558168831745301694298285428419905180397968391426475300606470546152811587) (1389747042271940367482045065134367191838186662721310535774674410288680158755043765872989853642064554665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F01LogH2 = N3.frac (62178755017722608322243722456934960136658113891383317008403930333031046214752) (310547207654131510313727479452271539283150372703246582975330793408026687728385) := rfl
  have hInt19 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (310547207654131510313727479452271539283150372703246582975330793408026687728385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1389747042271940367482045065134367191838186662721310535774674410288680158755043765872989853642064554665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6983430683031656777641 : Int) * (62178755017722608322243722456934960136658113891383317008403930333031046214752 : Int) * (1389747042271940367482045065134367191838186662721310535774674410288680158755043765872989853642064554665 : Int) = (434221025623472650761938220435771552349747453861440170195101750837915473078553342943185998797960032 : Int) * 4475155493330842114901929 * 310547207654131510313727479452271539283150372703246582975330793408026687728385 := rfl
  have hBridge23 : ((q11EdgeS003G029082F01LogY ^ 2) * q11EdgeS003G029082F01LogH2) = N3.frac (434221025623472650761938220435771552349747453861440170195101750837915473078553342943185998797960032) (1389747042271940367482045065134367191838186662721310535774674410288680158755043765872989853642064554665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1389747042271940367482045065134367191838186662721310535774674410288680158755043765872989853642064554665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1389747042271940367482045065134367191838186662721310535774674410288680158755043765872989853642064554665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1389747042271940367482045065134367191838186662721310535774674410288680158755043765872989853642064554665 + (434221025623472650761938220435771552349747453861440170195101750837915473078553342943185998797960032 : Int) * 3) * (1389747042271940367482045065134367191838186662721310535774674410288680158755043765872989853642064554665 : Int) = (463683235116270261811443626598558168831745301694298285428419905180397968391426475300606470546152811587 : Int) * 3 * 1389747042271940367482045065134367191838186662721310535774674410288680158755043765872989853642064554665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082F01LogY ^ 2) * q11EdgeS003G029082F01LogH2)) = N3.frac (463683235116270261811443626598558168831745301694298285428419905180397968391426475300606470546152811587) (1389747042271940367482045065134367191838186662721310535774674410288680158755043765872989853642064554665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1389747042271940367482045065134367191838186662721310535774674410288680158755043765872989853642064554665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1389747042271940367482045065134367191838186662721310535774674410288680158755043765872989853642064554665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (463683235116270261811443626598558168831745301694298285428419905180397968391426475300606470546152811587 : Int) * 1389747042271940367482045065134367191838186662721310535774674410288680158755043765872989853642064554665 = (463683235116270261811443626598558168831745301694298285428419905180397968391426475300606470546152811587 : Int) * 1389747042271940367482045065134367191838186662721310535774674410288680158755043765872989853642064554665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082F01LogY ^ 2) * q11EdgeS003G029082F01LogH2)) = q11EdgeS003G029082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F01LogY ^ 2) 1 4 q11EdgeS003G029082F01LogH2 q11EdgeS003G029082F01LogH1 q11EdgeS003G029082F01LogH2_exact hBridge32
theorem q11EdgeS003G029082F01LogH0_exact : hsum (q11EdgeS003G029082F01LogY ^ 2) 0 6 = q11EdgeS003G029082F01LogH0 := by
  have hBridge1 : q11EdgeS003G029082F01LogY = N3.frac (-83566923379) (2115456332173) := rfl
  have hInt2 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83566923379 : Int) * (-83566923379 : Int) * (4475155493330842114901929 : Int) = (6983430683031656777641 : Int) * 2115456332173 * 2115456332173 := rfl
  have hBridge6 : (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) = N3.frac (6983430683031656777641) (4475155493330842114901929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F01LogY ^ 2) = (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) := pow_two q11EdgeS003G029082F01LogY
  have hBridge8 : (q11EdgeS003G029082F01LogY ^ 2) = N3.frac (6983430683031656777641) (4475155493330842114901929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F01LogH0 = N3.frac (6222572210294882329485586240131564263493217311781590025949927228745081604817048586455779830838569866048938526239676220161775052) (6219334110563563985949661826258591671728680970188175060719554426517657527955072760491549778429270135059224627140370803534448785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F01LogH1 = N3.frac (463683235116270261811443626598558168831745301694298285428419905180397968391426475300606470546152811587) (1389747042271940367482045065134367191838186662721310535774674410288680158755043765872989853642064554665) := rfl
  have hInt19 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1389747042271940367482045065134367191838186662721310535774674410288680158755043765872989853642064554665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6219334110563563985949661826258591671728680970188175060719554426517657527955072760491549778429270135059224627140370803534448785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6983430683031656777641 : Int) * (463683235116270261811443626598558168831745301694298285428419905180397968391426475300606470546152811587 : Int) * (6219334110563563985949661826258591671728680970188175060719554426517657527955072760491549778429270135059224627140370803534448785 : Int) = (3238099731318343535924413872972591764536341593414965230372802227424076861975825964230052409299730989713899099305416627326267 : Int) * 4475155493330842114901929 * 1389747042271940367482045065134367191838186662721310535774674410288680158755043765872989853642064554665 := rfl
  have hBridge23 : ((q11EdgeS003G029082F01LogY ^ 2) * q11EdgeS003G029082F01LogH1) = N3.frac (3238099731318343535924413872972591764536341593414965230372802227424076861975825964230052409299730989713899099305416627326267) (6219334110563563985949661826258591671728680970188175060719554426517657527955072760491549778429270135059224627140370803534448785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6219334110563563985949661826258591671728680970188175060719554426517657527955072760491549778429270135059224627140370803534448785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6219334110563563985949661826258591671728680970188175060719554426517657527955072760491549778429270135059224627140370803534448785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6219334110563563985949661826258591671728680970188175060719554426517657527955072760491549778429270135059224627140370803534448785 + (3238099731318343535924413872972591764536341593414965230372802227424076861975825964230052409299730989713899099305416627326267 : Int) * 1) * (6219334110563563985949661826258591671728680970188175060719554426517657527955072760491549778429270135059224627140370803534448785 : Int) = (6222572210294882329485586240131564263493217311781590025949927228745081604817048586455779830838569866048938526239676220161775052 : Int) * 1 * 6219334110563563985949661826258591671728680970188175060719554426517657527955072760491549778429270135059224627140370803534448785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082F01LogY ^ 2) * q11EdgeS003G029082F01LogH1)) = N3.frac (6222572210294882329485586240131564263493217311781590025949927228745081604817048586455779830838569866048938526239676220161775052) (6219334110563563985949661826258591671728680970188175060719554426517657527955072760491549778429270135059224627140370803534448785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6219334110563563985949661826258591671728680970188175060719554426517657527955072760491549778429270135059224627140370803534448785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6219334110563563985949661826258591671728680970188175060719554426517657527955072760491549778429270135059224627140370803534448785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6222572210294882329485586240131564263493217311781590025949927228745081604817048586455779830838569866048938526239676220161775052 : Int) * 6219334110563563985949661826258591671728680970188175060719554426517657527955072760491549778429270135059224627140370803534448785 = (6222572210294882329485586240131564263493217311781590025949927228745081604817048586455779830838569866048938526239676220161775052 : Int) * 6219334110563563985949661826258591671728680970188175060719554426517657527955072760491549778429270135059224627140370803534448785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082F01LogY ^ 2) * q11EdgeS003G029082F01LogH1)) = q11EdgeS003G029082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F01LogY ^ 2) 0 5 q11EdgeS003G029082F01LogH1 q11EdgeS003G029082F01LogH0 q11EdgeS003G029082F01LogH1_exact hBridge32
theorem q11EdgeS003G029082F01LogP0_exact : (q11EdgeS003G029082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G029082F01LogP0 := by
  have hBridge1 : q11EdgeS003G029082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G029082F01LogP1_exact : (q11EdgeS003G029082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G029082F01LogP1 := by
  have hBridge1 : q11EdgeS003G029082F01LogP1 = N3.frac (6983430683031656777641) (4475155493330842114901929) := rfl
  have hBridge2 : q11EdgeS003G029082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082F01LogY = N3.frac (-83566923379) (2115456332173) := rfl
  have hInt4 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83566923379 : Int) * (-83566923379 : Int) * (4475155493330842114901929 : Int) = (6983430683031656777641 : Int) * 2115456332173 * 2115456332173 := rfl
  have hBridge8 : (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) = N3.frac (6983430683031656777641) (4475155493330842114901929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F01LogY ^ 2) = (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) := pow_two q11EdgeS003G029082F01LogY
  have hBridge10 : (q11EdgeS003G029082F01LogY ^ 2) = N3.frac (6983430683031656777641) (4475155493330842114901929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6983430683031656777641 : Int) * (4475155493330842114901929 : Int) = (6983430683031656777641 : Int) * 1 * 4475155493330842114901929 := rfl
  have hBridge15 : (q11EdgeS003G029082F01LogP0 * (q11EdgeS003G029082F01LogY ^ 2)) = N3.frac (6983430683031656777641) (4475155493330842114901929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6983430683031656777641 : Int) * 4475155493330842114901929 = (6983430683031656777641 : Int) * 4475155493330842114901929 := rfl
  have hBridge19 : (q11EdgeS003G029082F01LogP0 * (q11EdgeS003G029082F01LogY ^ 2)) = q11EdgeS003G029082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F01LogY ^ 2) 0 q11EdgeS003G029082F01LogP0 q11EdgeS003G029082F01LogP1 q11EdgeS003G029082F01LogP0_exact hBridge19
theorem q11EdgeS003G029082F01LogP2_exact : (q11EdgeS003G029082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G029082F01LogP2 := by
  have hBridge1 : q11EdgeS003G029082F01LogP2 = N3.frac (48768304104707992313607137669176611717524881) (20027016689489212864747665946284775190889287921041) := rfl
  have hBridge2 : q11EdgeS003G029082F01LogP1 = N3.frac (6983430683031656777641) (4475155493330842114901929) := rfl
  have hBridge3 : q11EdgeS003G029082F01LogY = N3.frac (-83566923379) (2115456332173) := rfl
  have hInt4 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83566923379 : Int) * (-83566923379 : Int) * (4475155493330842114901929 : Int) = (6983430683031656777641 : Int) * 2115456332173 * 2115456332173 := rfl
  have hBridge8 : (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) = N3.frac (6983430683031656777641) (4475155493330842114901929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F01LogY ^ 2) = (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) := pow_two q11EdgeS003G029082F01LogY
  have hBridge10 : (q11EdgeS003G029082F01LogY ^ 2) = N3.frac (6983430683031656777641) (4475155493330842114901929) := hBridge9.trans hBridge8
  have hInt11 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20027016689489212864747665946284775190889287921041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6983430683031656777641 : Int) * (6983430683031656777641 : Int) * (20027016689489212864747665946284775190889287921041 : Int) = (48768304104707992313607137669176611717524881 : Int) * 4475155493330842114901929 * 4475155493330842114901929 := rfl
  have hBridge15 : (q11EdgeS003G029082F01LogP1 * (q11EdgeS003G029082F01LogY ^ 2)) = N3.frac (48768304104707992313607137669176611717524881) (20027016689489212864747665946284775190889287921041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20027016689489212864747665946284775190889287921041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20027016689489212864747665946284775190889287921041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48768304104707992313607137669176611717524881 : Int) * 20027016689489212864747665946284775190889287921041 = (48768304104707992313607137669176611717524881 : Int) * 20027016689489212864747665946284775190889287921041 := rfl
  have hBridge19 : (q11EdgeS003G029082F01LogP1 * (q11EdgeS003G029082F01LogY ^ 2)) = q11EdgeS003G029082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F01LogY ^ 2) 1 q11EdgeS003G029082F01LogP1 q11EdgeS003G029082F01LogP2 q11EdgeS003G029082F01LogP1_exact hBridge19
theorem q11EdgeS003G029082F01LogP3_exact : (q11EdgeS003G029082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G029082F01LogP3 := by
  have hBridge1 : q11EdgeS003G029082F01LogP3 = N3.frac (340570071244236485637143652100640451909964181808023203260701985721) (89624013752996106872648623218548784785901983464140427987108454086010588089) := rfl
  have hBridge2 : q11EdgeS003G029082F01LogP2 = N3.frac (48768304104707992313607137669176611717524881) (20027016689489212864747665946284775190889287921041) := rfl
  have hBridge3 : q11EdgeS003G029082F01LogY = N3.frac (-83566923379) (2115456332173) := rfl
  have hInt4 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83566923379 : Int) * (-83566923379 : Int) * (4475155493330842114901929 : Int) = (6983430683031656777641 : Int) * 2115456332173 * 2115456332173 := rfl
  have hBridge8 : (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) = N3.frac (6983430683031656777641) (4475155493330842114901929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F01LogY ^ 2) = (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) := pow_two q11EdgeS003G029082F01LogY
  have hBridge10 : (q11EdgeS003G029082F01LogY ^ 2) = N3.frac (6983430683031656777641) (4475155493330842114901929) := hBridge9.trans hBridge8
  have hInt11 : (20027016689489212864747665946284775190889287921041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (89624013752996106872648623218548784785901983464140427987108454086010588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48768304104707992313607137669176611717524881 : Int) * (6983430683031656777641 : Int) * (89624013752996106872648623218548784785901983464140427987108454086010588089 : Int) = (340570071244236485637143652100640451909964181808023203260701985721 : Int) * 20027016689489212864747665946284775190889287921041 * 4475155493330842114901929 := rfl
  have hBridge15 : (q11EdgeS003G029082F01LogP2 * (q11EdgeS003G029082F01LogY ^ 2)) = N3.frac (340570071244236485637143652100640451909964181808023203260701985721) (89624013752996106872648623218548784785901983464140427987108454086010588089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (89624013752996106872648623218548784785901983464140427987108454086010588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (89624013752996106872648623218548784785901983464140427987108454086010588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (340570071244236485637143652100640451909964181808023203260701985721 : Int) * 89624013752996106872648623218548784785901983464140427987108454086010588089 = (340570071244236485637143652100640451909964181808023203260701985721 : Int) * 89624013752996106872648623218548784785901983464140427987108454086010588089 := rfl
  have hBridge19 : (q11EdgeS003G029082F01LogP2 * (q11EdgeS003G029082F01LogY ^ 2)) = q11EdgeS003G029082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F01LogY ^ 2) 2 q11EdgeS003G029082F01LogP2 q11EdgeS003G029082F01LogP3 q11EdgeS003G029082F01LogP2_exact hBridge19
theorem q11EdgeS003G029082F01LogP4_exact : (q11EdgeS003G029082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G029082F01LogP4 := by
  have hBridge1 : q11EdgeS003G029082F01LogP4 = N3.frac (2378347485249278411723076107186924282623954458008943143082502983098451866358536854064161) (401081397481079471134789340587118958683459354320724541349112383921697015513721144552089423850523681) := rfl
  have hBridge2 : q11EdgeS003G029082F01LogP3 = N3.frac (340570071244236485637143652100640451909964181808023203260701985721) (89624013752996106872648623218548784785901983464140427987108454086010588089) := rfl
  have hBridge3 : q11EdgeS003G029082F01LogY = N3.frac (-83566923379) (2115456332173) := rfl
  have hInt4 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83566923379 : Int) * (-83566923379 : Int) * (4475155493330842114901929 : Int) = (6983430683031656777641 : Int) * 2115456332173 * 2115456332173 := rfl
  have hBridge8 : (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) = N3.frac (6983430683031656777641) (4475155493330842114901929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F01LogY ^ 2) = (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) := pow_two q11EdgeS003G029082F01LogY
  have hBridge10 : (q11EdgeS003G029082F01LogY ^ 2) = N3.frac (6983430683031656777641) (4475155493330842114901929) := hBridge9.trans hBridge8
  have hInt11 : (89624013752996106872648623218548784785901983464140427987108454086010588089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (401081397481079471134789340587118958683459354320724541349112383921697015513721144552089423850523681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (340570071244236485637143652100640451909964181808023203260701985721 : Int) * (6983430683031656777641 : Int) * (401081397481079471134789340587118958683459354320724541349112383921697015513721144552089423850523681 : Int) = (2378347485249278411723076107186924282623954458008943143082502983098451866358536854064161 : Int) * 89624013752996106872648623218548784785901983464140427987108454086010588089 * 4475155493330842114901929 := rfl
  have hBridge15 : (q11EdgeS003G029082F01LogP3 * (q11EdgeS003G029082F01LogY ^ 2)) = N3.frac (2378347485249278411723076107186924282623954458008943143082502983098451866358536854064161) (401081397481079471134789340587118958683459354320724541349112383921697015513721144552089423850523681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (401081397481079471134789340587118958683459354320724541349112383921697015513721144552089423850523681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (401081397481079471134789340587118958683459354320724541349112383921697015513721144552089423850523681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2378347485249278411723076107186924282623954458008943143082502983098451866358536854064161 : Int) * 401081397481079471134789340587118958683459354320724541349112383921697015513721144552089423850523681 = (2378347485249278411723076107186924282623954458008943143082502983098451866358536854064161 : Int) * 401081397481079471134789340587118958683459354320724541349112383921697015513721144552089423850523681 := rfl
  have hBridge19 : (q11EdgeS003G029082F01LogP3 * (q11EdgeS003G029082F01LogY ^ 2)) = q11EdgeS003G029082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F01LogY ^ 2) 3 q11EdgeS003G029082F01LogP3 q11EdgeS003G029082F01LogP4 q11EdgeS003G029082F01LogP3_exact hBridge19
theorem q11EdgeS003G029082F01LogP5_exact : (q11EdgeS003G029082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G029082F01LogP5 := by
  have hBridge1 : q11EdgeS003G029082F01LogP5 = N3.frac (16609024803400991581530004520208982919667623656892018600102110317278733617580488617602608827623175811924224201) (1794901619210263776608849011907241463702361030357337679861343268836264798832632831310692576747264108242200469593180607080649) := rfl
  have hBridge2 : q11EdgeS003G029082F01LogP4 = N3.frac (2378347485249278411723076107186924282623954458008943143082502983098451866358536854064161) (401081397481079471134789340587118958683459354320724541349112383921697015513721144552089423850523681) := rfl
  have hBridge3 : q11EdgeS003G029082F01LogY = N3.frac (-83566923379) (2115456332173) := rfl
  have hInt4 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83566923379 : Int) * (-83566923379 : Int) * (4475155493330842114901929 : Int) = (6983430683031656777641 : Int) * 2115456332173 * 2115456332173 := rfl
  have hBridge8 : (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) = N3.frac (6983430683031656777641) (4475155493330842114901929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F01LogY ^ 2) = (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) := pow_two q11EdgeS003G029082F01LogY
  have hBridge10 : (q11EdgeS003G029082F01LogY ^ 2) = N3.frac (6983430683031656777641) (4475155493330842114901929) := hBridge9.trans hBridge8
  have hInt11 : (401081397481079471134789340587118958683459354320724541349112383921697015513721144552089423850523681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1794901619210263776608849011907241463702361030357337679861343268836264798832632831310692576747264108242200469593180607080649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2378347485249278411723076107186924282623954458008943143082502983098451866358536854064161 : Int) * (6983430683031656777641 : Int) * (1794901619210263776608849011907241463702361030357337679861343268836264798832632831310692576747264108242200469593180607080649 : Int) = (16609024803400991581530004520208982919667623656892018600102110317278733617580488617602608827623175811924224201 : Int) * 401081397481079471134789340587118958683459354320724541349112383921697015513721144552089423850523681 * 4475155493330842114901929 := rfl
  have hBridge15 : (q11EdgeS003G029082F01LogP4 * (q11EdgeS003G029082F01LogY ^ 2)) = N3.frac (16609024803400991581530004520208982919667623656892018600102110317278733617580488617602608827623175811924224201) (1794901619210263776608849011907241463702361030357337679861343268836264798832632831310692576747264108242200469593180607080649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1794901619210263776608849011907241463702361030357337679861343268836264798832632831310692576747264108242200469593180607080649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1794901619210263776608849011907241463702361030357337679861343268836264798832632831310692576747264108242200469593180607080649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16609024803400991581530004520208982919667623656892018600102110317278733617580488617602608827623175811924224201 : Int) * 1794901619210263776608849011907241463702361030357337679861343268836264798832632831310692576747264108242200469593180607080649 = (16609024803400991581530004520208982919667623656892018600102110317278733617580488617602608827623175811924224201 : Int) * 1794901619210263776608849011907241463702361030357337679861343268836264798832632831310692576747264108242200469593180607080649 := rfl
  have hBridge19 : (q11EdgeS003G029082F01LogP4 * (q11EdgeS003G029082F01LogY ^ 2)) = q11EdgeS003G029082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F01LogY ^ 2) 4 q11EdgeS003G029082F01LogP4 q11EdgeS003G029082F01LogP5 q11EdgeS003G029082F01LogP4_exact hBridge19
theorem q11EdgeS003G029082F01LogP6_exact : (q11EdgeS003G029082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G029082F01LogP6 := by
  have hBridge1 : q11EdgeS003G029082F01LogP6 = N3.frac (115987973427304315568116448582611513169095787870375072037492886032706242014604117264648129444257921193052635131450894084872487889841) (8032463841197235309610436068907903398744226600293009247077612363057531382299518441719984726307795666528223752247359266372821285725030075415628671921) := rfl
  have hBridge2 : q11EdgeS003G029082F01LogP5 = N3.frac (16609024803400991581530004520208982919667623656892018600102110317278733617580488617602608827623175811924224201) (1794901619210263776608849011907241463702361030357337679861343268836264798832632831310692576747264108242200469593180607080649) := rfl
  have hBridge3 : q11EdgeS003G029082F01LogY = N3.frac (-83566923379) (2115456332173) := rfl
  have hInt4 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83566923379 : Int) * (-83566923379 : Int) * (4475155493330842114901929 : Int) = (6983430683031656777641 : Int) * 2115456332173 * 2115456332173 := rfl
  have hBridge8 : (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) = N3.frac (6983430683031656777641) (4475155493330842114901929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F01LogY ^ 2) = (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) := pow_two q11EdgeS003G029082F01LogY
  have hBridge10 : (q11EdgeS003G029082F01LogY ^ 2) = N3.frac (6983430683031656777641) (4475155493330842114901929) := hBridge9.trans hBridge8
  have hInt11 : (1794901619210263776608849011907241463702361030357337679861343268836264798832632831310692576747264108242200469593180607080649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8032463841197235309610436068907903398744226600293009247077612363057531382299518441719984726307795666528223752247359266372821285725030075415628671921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16609024803400991581530004520208982919667623656892018600102110317278733617580488617602608827623175811924224201 : Int) * (6983430683031656777641 : Int) * (8032463841197235309610436068907903398744226600293009247077612363057531382299518441719984726307795666528223752247359266372821285725030075415628671921 : Int) = (115987973427304315568116448582611513169095787870375072037492886032706242014604117264648129444257921193052635131450894084872487889841 : Int) * 1794901619210263776608849011907241463702361030357337679861343268836264798832632831310692576747264108242200469593180607080649 * 4475155493330842114901929 := rfl
  have hBridge15 : (q11EdgeS003G029082F01LogP5 * (q11EdgeS003G029082F01LogY ^ 2)) = N3.frac (115987973427304315568116448582611513169095787870375072037492886032706242014604117264648129444257921193052635131450894084872487889841) (8032463841197235309610436068907903398744226600293009247077612363057531382299518441719984726307795666528223752247359266372821285725030075415628671921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8032463841197235309610436068907903398744226600293009247077612363057531382299518441719984726307795666528223752247359266372821285725030075415628671921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8032463841197235309610436068907903398744226600293009247077612363057531382299518441719984726307795666528223752247359266372821285725030075415628671921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (115987973427304315568116448582611513169095787870375072037492886032706242014604117264648129444257921193052635131450894084872487889841 : Int) * 8032463841197235309610436068907903398744226600293009247077612363057531382299518441719984726307795666528223752247359266372821285725030075415628671921 = (115987973427304315568116448582611513169095787870375072037492886032706242014604117264648129444257921193052635131450894084872487889841 : Int) * 8032463841197235309610436068907903398744226600293009247077612363057531382299518441719984726307795666528223752247359266372821285725030075415628671921 := rfl
  have hBridge19 : (q11EdgeS003G029082F01LogP5 * (q11EdgeS003G029082F01LogY ^ 2)) = q11EdgeS003G029082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F01LogY ^ 2) 5 q11EdgeS003G029082F01LogP5 q11EdgeS003G029082F01LogP6 q11EdgeS003G029082F01LogP5_exact hBridge19
def q11EdgeS003G029082F01LogPositive : QI := ⟨((2961580241631 : Rat) / 1099511627776), ((1480790120817 : Rat) / 549755813888)⟩
theorem q11EdgeS003G029082F01LogPositive_exact : logPos q11EdgeS003G029082F01LogArgument q11EdgeS003G029082F01LogK = q11EdgeS003G029082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G029082F01LogArgument q11EdgeS003G029082F01LogK q11EdgeS003G029082F01LogDown q11EdgeS003G029082F01LogUp q11EdgeS003G029082F01LogY q11EdgeS003G029082F01LogH0 q11EdgeS003G029082F01LogP6 q11EdgeS003G029082F01LogPositive
    q11EdgeS003G029082F01LogDown_exact q11EdgeS003G029082F01LogUp_exact q11EdgeS003G029082F01LogY_exact q11EdgeS003G029082F01LogH0_exact q11EdgeS003G029082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F01LogDown = N3.frac (1015944704397) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G029082F01LogUp = N3.frac (507972352199) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G029082F01LogY = N3.frac (-83566923379) (2115456332173) := rfl
  have hBridge7 : q11EdgeS003G029082F01LogH0 = N3.frac (6222572210294882329485586240131564263493217311781590025949927228745081604817048586455779830838569866048938526239676220161775052) (6219334110563563985949661826258591671728680970188175060719554426517657527955072760491549778429270135059224627140370803534448785) := rfl
  have hBridge8 : q11EdgeS003G029082F01LogP6 = N3.frac (115987973427304315568116448582611513169095787870375072037492886032706242014604117264648129444257921193052635131450894084872487889841) (8032463841197235309610436068907903398744226600293009247077612363057531382299518441719984726307795666528223752247359266372821285725030075415628671921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1015944704397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1015944704396 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G029082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2115456332173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2115456332172 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-83566923379 : Int) * 1 < (0 : Int) * 2115456332173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83566923378 rfl
  have hBridge16 : q11EdgeS003G029082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G029082F01LogY) = N3.frac (83566923379) (2115456332173) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-83566923379) (2115456332173))
  have hInt18 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6219334110563563985949661826258591671728680970188175060719554426517657527955072760491549778429270135059224627140370803534448785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13156729726091224323691867713186713117303639903601539971566220173299890243107580435038795998836434633017795665859682329660161811369416259805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-83566923379 : Int) * (6222572210294882329485586240131564263493217311781590025949927228745081604817048586455779830838569866048938526239676220161775052 : Int) * (13156729726091224323691867713186713117303639903601539971566220173299890243107580435038795998836434633017795665859682329660161811369416259805 : Int) = (-520001215118007106623943017813971125686752257979848487681348190415166040792848656537270410295380349314049939286552203680027390755117740708 : Int) * 2115456332173 * 6219334110563563985949661826258591671728680970188175060719554426517657527955072760491549778429270135059224627140370803534448785 := rfl
  have hBridge22 : (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogH0) = N3.frac (-520001215118007106623943017813971125686752257979848487681348190415166040792848656537270410295380349314049939286552203680027390755117740708) (13156729726091224323691867713186713117303639903601539971566220173299890243107580435038795998836434633017795665859682329660161811369416259805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13156729726091224323691867713186713117303639903601539971566220173299890243107580435038795998836434633017795665859682329660161811369416259805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13156729726091224323691867713186713117303639903601539971566220173299890243107580435038795998836434633017795665859682329660161811369416259805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-520001215118007106623943017813971125686752257979848487681348190415166040792848656537270410295380349314049939286552203680027390755117740708 : Int) * (13156729726091224323691867713186713117303639903601539971566220173299890243107580435038795998836434633017795665859682329660161811369416259805 : Int) = (-1040002430236014213247886035627942251373504515959696975362696380830332081585697313074540820590760698628099878573104407360054781510235481416 : Int) * 1 * 13156729726091224323691867713186713117303639903601539971566220173299890243107580435038795998836434633017795665859682329660161811369416259805 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogH0)) = N3.frac (-1040002430236014213247886035627942251373504515959696975362696380830332081585697313074540820590760698628099878573104407360054781510235481416) (13156729726091224323691867713186713117303639903601539971566220173299890243107580435038795998836434633017795665859682329660161811369416259805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8032463841197235309610436068907903398744226600293009247077612363057531382299518441719984726307795666528223752247359266372821285725030075415628671921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16992326495811350141136499143815018009638862298015430668915578168615964581783181937225131350628670681370540043713858099466052614673894166358859408822933814014333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83566923379 : Int) * (115987973427304315568116448582611513169095787870375072037492886032706242014604117264648129444257921193052635131450894084872487889841 : Int) * (16992326495811350141136499143815018009638862298015430668915578168615964581783181937225131350628670681370540043713858099466052614673894166358859408822933814014333 : Int) = (9692758088285027765596824114052689472725077175675271228948773422352741814449452866472781298663975551853649827144000459091583518475448239492739 : Int) * 2115456332173 * 8032463841197235309610436068907903398744226600293009247077612363057531382299518441719984726307795666528223752247359266372821285725030075415628671921 := rfl
  have hBridge32 : ((-q11EdgeS003G029082F01LogY) * q11EdgeS003G029082F01LogP6) = N3.frac (9692758088285027765596824114052689472725077175675271228948773422352741814449452866472781298663975551853649827144000459091583518475448239492739) (16992326495811350141136499143815018009638862298015430668915578168615964581783181937225131350628670681370540043713858099466052614673894166358859408822933814014333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2115456332173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-83566923379 : Int) * (-83566923379 : Int) * (4475155493330842114901929 : Int) = (6983430683031656777641 : Int) * 2115456332173 * 2115456332173 := rfl
  have hBridge37 : (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) = N3.frac (6983430683031656777641) (4475155493330842114901929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G029082F01LogY ^ 2) = (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogY) := pow_two q11EdgeS003G029082F01LogY
  have hBridge39 : (q11EdgeS003G029082F01LogY ^ 2) = N3.frac (6983430683031656777641) (4475155493330842114901929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4475155493330842114901929 - (6983430683031656777641 : Int) * 1) * (4475155493330842114901929 : Int) = (4468172062647810458124288 : Int) * 1 * 4475155493330842114901929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G029082F01LogY ^ 2)) = N3.frac (4468172062647810458124288) (4475155493330842114901929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (16992326495811350141136499143815018009638862298015430668915578168615964581783181937225131350628670681370540043713858099466052614673894166358859408822933814014333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4475155493330842114901929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (16965810158132406377423215646686492266448186062497085994825709557317118672352075787271141111557869661132536048145634261963088173561374977799528979387707373387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4468172062647810458124288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9692758088285027765596824114052689472725077175675271228948773422352741814449452866472781298663975551853649827144000459091583518475448239492739 : Int) * 4475155493330842114901929 * (16965810158132406377423215646686492266448186062497085994825709557317118672352075787271141111557869661132536048145634261963088173561374977799528979387707373387776 : Int) = (9692758088285027765596824114052689472725077175675271228948773422352741814449452866472781298663975551853649827144000459091583518475448239492739 : Int) * 16992326495811350141136499143815018009638862298015430668915578168615964581783181937225131350628670681370540043713858099466052614673894166358859408822933814014333 * (4468172062647810458124288 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G029082F01LogY) * q11EdgeS003G029082F01LogP6) / ((1 : Rat) - (q11EdgeS003G029082F01LogY ^ 2))) = N3.frac (9692758088285027765596824114052689472725077175675271228948773422352741814449452866472781298663975551853649827144000459091583518475448239492739) (16965810158132406377423215646686492266448186062497085994825709557317118672352075787271141111557869661132536048145634261963088173561374977799528979387707373387776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16965810158132406377423215646686492266448186062497085994825709557317118672352075787271141111557869661132536048145634261963088173561374977799528979387707373387776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (8482905079066203188711607823343246133224093031248542997412854778658559336176037893635570555778934830566268024072817130981544086780687488899764489693853686693888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9692758088285027765596824114052689472725077175675271228948773422352741814449452866472781298663975551853649827144000459091583518475448239492739 : Int) * (8482905079066203188711607823343246133224093031248542997412854778658559336176037893635570555778934830566268024072817130981544086780687488899764489693853686693888 : Int) = (9692758088285027765596824114052689472725077175675271228948773422352741814449452866472781298663975551853649827144000459091583518475448239492739 : Int) * 1 * 16965810158132406377423215646686492266448186062497085994825709557317118672352075787271141111557869661132536048145634261963088173561374977799528979387707373387776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G029082F01LogY) * q11EdgeS003G029082F01LogP6) / ((1 : Rat) - (q11EdgeS003G029082F01LogY ^ 2)))) = N3.frac (9692758088285027765596824114052689472725077175675271228948773422352741814449452866472781298663975551853649827144000459091583518475448239492739) (8482905079066203188711607823343246133224093031248542997412854778658559336176037893635570555778934830566268024072817130981544086780687488899764489693853686693888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G029082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G029082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G029082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G029082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((507972352199 : Int) * 1099511627776 - (1015944704397 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G029082F01LogUp - q11EdgeS003G029082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1015944704397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1015944704397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1015944704397 : Int) = (1 : Int) * 1099511627776 * (1015944704397 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G029082F01LogUp - q11EdgeS003G029082F01LogDown) / q11EdgeS003G029082F01LogDown) = N3.frac (1) (1015944704397) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13156729726091224323691867713186713117303639903601539971566220173299890243107580435038795998836434633017795665859682329660161811369416259805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8482905079066203188711607823343246133224093031248542997412854778658559336176037893635570555778934830566268024072817130981544086780687488899764489693853686693888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (466559779348641175379138430283878537327325116718669864857707012826220763489682084149956380567841415681144741324004942203984924772937811889487046933161952768163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1040002430236014213247886035627942251373504515959696975362696380830332081585697313074540820590760698628099878573104407360054781510235481416 : Int) * 8482905079066203188711607823343246133224093031248542997412854778658559336176037893635570555778934830566268024072817130981544086780687488899764489693853686693888 - (9692758088285027765596824114052689472725077175675271228948773422352741814449452866472781298663975551853649827144000459091583518475448239492739 : Int) * 13156729726091224323691867713186713117303639903601539971566220173299890243107580435038795998836434633017795665859682329660161811369416259805) * (466559779348641175379138430283878537327325116718669864857707012826220763489682084149956380567841415681144741324004942203984924772937811889487046933161952768163840 : Int) = (-36880236538622121363662646463458310035956825100659015598205689283132965571373300506487267052104845066413151218916999457462965729867469730999740082659919807356453 : Int) * 13156729726091224323691867713186713117303639903601539971566220173299890243107580435038795998836434633017795665859682329660161811369416259805 * 8482905079066203188711607823343246133224093031248542997412854778658559336176037893635570555778934830566268024072817130981544086780687488899764489693853686693888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082F01LogY) * q11EdgeS003G029082F01LogP6) / ((1 : Rat) - (q11EdgeS003G029082F01LogY ^ 2))))) = N3.frac (-36880236538622121363662646463458310035956825100659015598205689283132965571373300506487267052104845066413151218916999457462965729867469730999740082659919807356453) (466559779348641175379138430283878537327325116718669864857707012826220763489682084149956380567841415681144741324004942203984924772937811889487046933161952768163840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G029082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (466559779348641175379138430283878537327325116718669864857707012826220763489682084149956380567841415681144741324004942203984924772937811889487046933161952768163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (44494607863296620881952136066806653721554290458552347646494580538389278744667251982684743935379163330187296039963239879988186337751179875324921315494723584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-36880236538622121363662646463458310035956825100659015598205689283132965571373300506487267052104845066413151218916999457462965729867469730999740082659919807356453 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 466559779348641175379138430283878537327325116718669864857707012826220763489682084149956380567841415681144741324004942203984924772937811889487046933161952768163840) * (44494607863296620881952136066806653721554290458552347646494580538389278744667251982684743935379163330187296039963239879988186337751179875324921315494723584000000000000000000000 : Int) = (119848074525270575414246254665836586278592295094355225741401875344985137501367852654046309221988152177468618957214412736443240184194434290391775037438065337032248224225098058987 : Int) * 466559779348641175379138430283878537327325116718669864857707012826220763489682084149956380567841415681144741324004942203984924772937811889487046933161952768163840 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082F01LogY) * q11EdgeS003G029082F01LogP6) / ((1 : Rat) - (q11EdgeS003G029082F01LogY ^ 2))))) + ((q11EdgeS003G029082F01LogK : Rat) * L2.lo)) = N3.frac (119848074525270575414246254665836586278592295094355225741401875344985137501367852654046309221988152177468618957214412736443240184194434290391775037438065337032248224225098058987) (44494607863296620881952136066806653721554290458552347646494580538389278744667251982684743935379163330187296039963239879988186337751179875324921315494723584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13156729726091224323691867713186713117303639903601539971566220173299890243107580435038795998836434633017795665859682329660161811369416259805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8482905079066203188711607823343246133224093031248542997412854778658559336176037893635570555778934830566268024072817130981544086780687488899764489693853686693888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (155519926449547058459712810094626179109108372239556621619235670942073587829894028049985460189280471893714913774668314067994974924312603963162348977720650922721280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1040002430236014213247886035627942251373504515959696975362696380830332081585697313074540820590760698628099878573104407360054781510235481416 : Int) * 8482905079066203188711607823343246133224093031248542997412854778658559336176037893635570555778934830566268024072817130981544086780687488899764489693853686693888 + (9692758088285027765596824114052689472725077175675271228948773422352741814449452866472781298663975551853649827144000459091583518475448239492739 : Int) * 13156729726091224323691867713186713117303639903601539971566220173299890243107580435038795998836434633017795665859682329660161811369416259805) * (155519926449547058459712810094626179109108372239556621619235670942073587829894028049985460189280471893714913774668314067994974924312603963162348977720650922721280 : Int) = (-12293412179540706765819752250701751940102057518287724532815733319617710129002741349228555820888343251469069455293229584520494914675806410308517683453537821051721 : Int) * 13156729726091224323691867713186713117303639903601539971566220173299890243107580435038795998836434633017795665859682329660161811369416259805 * 8482905079066203188711607823343246133224093031248542997412854778658559336176037893635570555778934830566268024072817130981544086780687488899764489693853686693888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082F01LogY) * q11EdgeS003G029082F01LogP6) / ((1 : Rat) - (q11EdgeS003G029082F01LogY ^ 2))))) = N3.frac (-12293412179540706765819752250701751940102057518287724532815733319617710129002741349228555820888343251469069455293229584520494914675806410308517683453537821051721) (155519926449547058459712810094626179109108372239556621619235670942073587829894028049985460189280471893714913774668314067994974924312603963162348977720650922721280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (155519926449547058459712810094626179109108372239556621619235670942073587829894028049985460189280471893714913774668314067994974924312603963162348977720650922721280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1015944704397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (466559779348641175379138430283878537327325116718669864857707012826220763489682084149956380567841415681144741324004942203984924772937811889487046933161952768163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12293412179540706765819752250701751940102057518287724532815733319617710129002741349228555820888343251469069455293229584520494914675806410308517683453537821051721 : Int) * 1015944704397 + (1 : Int) * 155519926449547058459712810094626179109108372239556621619235670942073587829894028049985460189280471893714913774668314067994974924312603963162348977720650922721280) * (466559779348641175379138430283878537327325116718669864857707012826220763489682084149956380567841415681144741324004942203984924772937811889487046933161952768163840 : Int) = (-36880236538162882922305496476739820576141741391694232127258035611582111228312332900555465680797907315855086332694748508871175629465676108445605763519943073620443 : Int) * 155519926449547058459712810094626179109108372239556621619235670942073587829894028049985460189280471893714913774668314067994974924312603963162348977720650922721280 * 1015944704397 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082F01LogY) * q11EdgeS003G029082F01LogP6) / ((1 : Rat) - (q11EdgeS003G029082F01LogY ^ 2))))) + ((q11EdgeS003G029082F01LogUp - q11EdgeS003G029082F01LogDown) / q11EdgeS003G029082F01LogDown)) = N3.frac (-36880236538162882922305496476739820576141741391694232127258035611582111228312332900555465680797907315855086332694748508871175629465676108445605763519943073620443) (466559779348641175379138430283878537327325116718669864857707012826220763489682084149956380567841415681144741324004942203984924772937811889487046933161952768163840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G029082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (466559779348641175379138430283878537327325116718669864857707012826220763489682084149956380567841415681144741324004942203984924772937811889487046933161952768163840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (44494607863296620881952136066806653721554290458552347646494580538389278744667251982684743935379163330187296039963239879988186337751179875324921315494723584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-36880236538162882922305496476739820576141741391694232127258035611582111228312332900555465680797907315855086332694748508871175629465676108445605763519943073620443 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 466559779348641175379138430283878537327325116718669864857707012826220763489682084149956380567841415681144741324004942203984924772937811889487046933161952768163840) * (44494607863296620881952136066806653721554290458552347646494580538389278744667251982684743935379163330187296039963239879988186337751179875324921315494723584000000000000000000000 : Int) = (119848074525314371805087108271499223432344778217190413426439197784028710289844014196675234967500701204640506393937513075504630971862453908556798270683126065228769810427018359573 : Int) * 466559779348641175379138430283878537327325116718669864857707012826220763489682084149956380567841415681144741324004942203984924772937811889487046933161952768163840 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082F01LogY) * q11EdgeS003G029082F01LogP6) / ((1 : Rat) - (q11EdgeS003G029082F01LogY ^ 2))))) + ((q11EdgeS003G029082F01LogUp - q11EdgeS003G029082F01LogDown) / q11EdgeS003G029082F01LogDown)) + ((q11EdgeS003G029082F01LogK : Rat) * L2.hi)) = N3.frac (119848074525314371805087108271499223432344778217190413426439197784028710289844014196675234967500701204640506393937513075504630971862453908556798270683126065228769810427018359573) (44494607863296620881952136066806653721554290458552347646494580538389278744667251982684743935379163330187296039963239879988186337751179875324921315494723584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (44494607863296620881952136066806653721554290458552347646494580538389278744667251982684743935379163330187296039963239879988186337751179875324921315494723584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2961580241631 : Int) * 44494607863296620881952136066806653721554290458552347646494580538389278744667251982684743935379163330187296039963239879988186337751179875324921315494723584000000000000000000000 ≤ (119848074525270575414246254665836586278592295094355225741401875344985137501367852654046309221988152177468618957214412736443240184194434290391775037438065337032248224225098058987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41009732756457508035580428750779671922034230732978395728739876484696618635931473315648946616213218284649250361585155972764241588007123996604703296294972518623003070014435622912 rfl
  have hInt115 : (119848074525270575414246254665836586278592295094355225741401875344985137501367852654046309221988152177468618957214412736443240184194434290391775037438065337032248224225098058987 : Int) * 1099511627776 < ((2961580241631 : Int)+1) * 44494607863296620881952136066806653721554290458552347646494580538389278744667251982684743935379163330187296039963239879988186337751179875324921315494723584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3484875106839112846371707316026981799520059725573951917754704053692660108735778667035797319165945045538045678378083907223944749744055878720218019199751065376996929985564377087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082F01LogY) * q11EdgeS003G029082F01LogP6) / ((1 : Rat) - (q11EdgeS003G029082F01LogY ^ 2))))) + ((q11EdgeS003G029082F01LogK : Rat) * L2.lo))) = N3.frac (2961580241631) 1099511627776 := root129_rdn_cert (2961580241631 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (44494607863296620881952136066806653721554290458552347646494580538389278744667251982684743935379163330187296039963239879988186337751179875324921315494723584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2961580241634 : Int)-1) * 44494607863296620881952136066806653721554290458552347646494580538389278744667251982684743935379163330187296039963239879988186337751179875324921315494723584000000000000000000000 < (119848074525314371805087108271499223432344778217190413426439197784028710289844014196675234967500701204640506393937513075504630971862453908556798270683126065228769810427018359573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175158014005111595121144644414669469410617561729294701119968656081773454858330141016567046222100921934911464425977156102906379431437620090100636634875416617894184346502299647 rfl
  have hInt119 : (119848074525314371805087108271499223432344778217190413426439197784028710289844014196675234967500701204640506393937513075504630971862453908556798270683126065228769810427018359573 : Int) * 1099511627776 ≤ (2961580241634 : Int) * 44494607863296620881952136066806653721554290458552347646494580538389278744667251982684743935379163330187296039963239879988186337751179875324921315494723584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44319449849291509286830991422391984252143672896823052945374611882307505289808921841668176889157062408252384575537262723885279958319742255234820678859848167382105815653497700352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082F01LogY) * q11EdgeS003G029082F01LogP6) / ((1 : Rat) - (q11EdgeS003G029082F01LogY ^ 2))))) + ((q11EdgeS003G029082F01LogUp - q11EdgeS003G029082F01LogDown) / q11EdgeS003G029082F01LogDown)) + ((q11EdgeS003G029082F01LogK : Rat) * L2.hi))) = N3.frac (2961580241634) 1099511627776 := root129_rup_cert (2961580241634 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G029082F01LogPositive.lo = N3.frac (2961580241631) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G029082F01LogPositive.hi = N3.frac (1480790120817) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2961580241631 : Int) * 1099511627776 = (2961580241631 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082F01LogY) * q11EdgeS003G029082F01LogP6) / ((1 : Rat) - (q11EdgeS003G029082F01LogY ^ 2))))) + ((q11EdgeS003G029082F01LogK : Rat) * L2.lo))) = q11EdgeS003G029082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2961580241634 : Int) * 549755813888 = (1480790120817 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G029082F01LogY * q11EdgeS003G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082F01LogY) * q11EdgeS003G029082F01LogP6) / ((1 : Rat) - (q11EdgeS003G029082F01LogY ^ 2))))) + ((q11EdgeS003G029082F01LogUp - q11EdgeS003G029082F01LogDown) / q11EdgeS003G029082F01LogDown)) + ((q11EdgeS003G029082F01LogK : Rat) * L2.hi))) = q11EdgeS003G029082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G029082F01LogValue : QI := ⟨((2961580241631 : Rat) / 1099511627776), ((1480790120817 : Rat) / 549755813888)⟩
theorem q11EdgeS003G029082F01LogValue_exact : logI q11EdgeS003G029082F01LogArgument = q11EdgeS003G029082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G029082F01LogArgument q11EdgeS003G029082F01LogK q11EdgeS003G029082F01LogPositive q11EdgeS003G029082F01LogValue q11EdgeS003G029082F01LogK_exact q11EdgeS003G029082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F01LogArgument = N3.frac (394771614329103387756889816949445243759504041) (26702731604872760189284668915924876025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26702731604872760189284668915924876025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26702731604872760189284668915924876024999999 rfl
  have hInt7 : (0 : Int) * 26702731604872760189284668915924876025000000 < (394771614329103387756889816949445243759504041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394771614329103387756889816949445243759504040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G029082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082F01LogPositive.lo = N3.frac (2961580241631) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G029082F01LogPositive.hi = N3.frac (1480790120817) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G029082F01LogValue.lo = N3.frac (2961580241631) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G029082F01LogValue.hi = N3.frac (1480790120817) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2961580241631 : Int) * 1099511627776 = (2961580241631 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G029082F01LogPositive.lo = q11EdgeS003G029082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1480790120817 : Int) * 549755813888 = (1480790120817 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G029082F01LogPositive.hi = q11EdgeS003G029082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G029082F01AtanMagnitude : Rat := ((19758049099678312540429 : Rat) / 2095497579050000000000)
def q11EdgeS003G029082F01AtanReduced : Rat := ((2095497579050000000000 : Rat) / 19758049099678312540429)
def q11EdgeS003G029082F01AtanRatio : Rat := ((2095497579050000000000 : Rat) / 19758049099678312540429)
def q11EdgeS003G029082F01AtanDown : Rat := ((116611915605 : Rat) / 1099511627776)
def q11EdgeS003G029082F01AtanUp : Rat := ((58305957803 : Rat) / 549755813888)
def q11EdgeS003G029082F01AtanIndex : Nat := 0
theorem q11EdgeS003G029082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G029082F01AtanArgument = q11EdgeS003G029082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G029082F01AtanArgument = N3.frac (19758049099678312540429) (2095497579050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (0 : Int) * 2095497579050000000000 ≤ (19758049099678312540429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19758049099678312540429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G029082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G029082F01AtanMagnitude = N3.frac (19758049099678312540429) (2095497579050000000000) := rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19758049099678312540429 : Int) * 2095497579050000000000 = (19758049099678312540429 : Int) * 2095497579050000000000 := rfl
  have hBridge11 : q11EdgeS003G029082F01AtanArgument = q11EdgeS003G029082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G029082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G029082F01AtanMagnitude = q11EdgeS003G029082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G029082F01AtanMagnitude = N3.frac (19758049099678312540429) (2095497579050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (1 : Int) * 2095497579050000000000 < (19758049099678312540429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17662551520628312540428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G029082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19758049099678312540429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19758049099678312540429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2095497579050000000000 * (19758049099678312540429 : Int) = (2095497579050000000000 : Int) * 1 * (19758049099678312540429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G029082F01AtanMagnitude) = N3.frac (2095497579050000000000) (19758049099678312540429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G029082F01AtanReduced = N3.frac (2095497579050000000000) (19758049099678312540429) := rfl
  have hInt14 : (19758049099678312540429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19758049099678312540429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2095497579050000000000 : Int) * 19758049099678312540429 = (2095497579050000000000 : Int) * 19758049099678312540429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G029082F01AtanMagnitude) = q11EdgeS003G029082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G029082F01AtanIndex_exact : atIdx q11EdgeS003G029082F01AtanReduced = q11EdgeS003G029082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G029082F01AtanReduced = N3.frac (2095497579050000000000) (19758049099678312540429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19758049099678312540429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19758049099678312540428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2095497579050000000000 : Int) * 8 < (1 : Int) * 19758049099678312540429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2994068467278312540428 rfl
  have hBridge13 : q11EdgeS003G029082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G029082F01AtanIndex]
theorem q11EdgeS003G029082F01AtanRatio_exact : (q11EdgeS003G029082F01AtanReduced - (q11EdgeS003G029082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G029082F01AtanReduced * ((q11EdgeS003G029082F01AtanIndex : Rat) / 4)) = q11EdgeS003G029082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G029082F01AtanReduced = N3.frac (2095497579050000000000) (19758049099678312540429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G029082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G029082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G029082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G029082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19758049099678312540429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19758049099678312540429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2095497579050000000000 : Int) * 1 - (0 : Int) * 19758049099678312540429) * (19758049099678312540429 : Int) = (2095497579050000000000 : Int) * 19758049099678312540429 * 1 := rfl
  have hBridge16 : (q11EdgeS003G029082F01AtanReduced - ((q11EdgeS003G029082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (2095497579050000000000) (19758049099678312540429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19758049099678312540429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2095497579050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19758049099678312540429 * 1 := rfl
  have hBridge22 : (q11EdgeS003G029082F01AtanReduced * ((q11EdgeS003G029082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G029082F01AtanReduced * ((q11EdgeS003G029082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19758049099678312540429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19758049099678312540429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2095497579050000000000 : Int) * 1 * (19758049099678312540429 : Int) = (2095497579050000000000 : Int) * 19758049099678312540429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082F01AtanReduced - ((q11EdgeS003G029082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082F01AtanReduced * ((q11EdgeS003G029082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2095497579050000000000) (19758049099678312540429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G029082F01AtanRatio = N3.frac (2095497579050000000000) (19758049099678312540429) := rfl
  have hInt35 : (19758049099678312540429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19758049099678312540429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2095497579050000000000 : Int) * 19758049099678312540429 = (2095497579050000000000 : Int) * 19758049099678312540429 := rfl
  have hBridge38 : ((q11EdgeS003G029082F01AtanReduced - ((q11EdgeS003G029082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082F01AtanReduced * ((q11EdgeS003G029082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G029082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G029082F01AtanDown_exact : rdn q11EdgeS003G029082F01AtanRatio = q11EdgeS003G029082F01AtanDown := by
  have hBridge1 : q11EdgeS003G029082F01AtanRatio = N3.frac (2095497579050000000000) (19758049099678312540429) := rfl
  have hInt2 : 0 < (19758049099678312540429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (116611915605 : Int) * 19758049099678312540429 ≤ (2095497579050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10799121079480301505455 rfl
  have hInt4 : (2095497579050000000000 : Int) * 1099511627776 < ((116611915605 : Int)+1) * 19758049099678312540429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8958928020198011034973 rfl
  have hBridge5 : (rdn q11EdgeS003G029082F01AtanRatio) = N3.frac (116611915605) 1099511627776 := root129_rdn_cert (116611915605 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082F01AtanDown = N3.frac (116611915605) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116611915605 : Int) * 1099511627776 = (116611915605 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G029082F01AtanRatio) = q11EdgeS003G029082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G029082F01AtanUp_exact : rup q11EdgeS003G029082F01AtanRatio = q11EdgeS003G029082F01AtanUp := by
  have hBridge1 : q11EdgeS003G029082F01AtanRatio = N3.frac (2095497579050000000000) (19758049099678312540429) := rfl
  have hInt2 : 0 < (19758049099678312540429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((116611915606 : Int)-1) * 19758049099678312540429 < (2095497579050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10799121079480301505454 rfl
  have hInt4 : (2095497579050000000000 : Int) * 1099511627776 ≤ (116611915606 : Int) * 19758049099678312540429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8958928020198011034974 rfl
  have hBridge5 : (rup q11EdgeS003G029082F01AtanRatio) = N3.frac (116611915606) 1099511627776 := root129_rup_cert (116611915606 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082F01AtanUp = N3.frac (58305957803) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116611915606 : Int) * 549755813888 = (58305957803 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G029082F01AtanRatio) = q11EdgeS003G029082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G029082F01AtanH0 : Rat := ((198092721162781298868185898982407352311157296169165362196127346342370774818831714212319362134520614613469508171019563680977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS003G029082F01AtanH1 : Rat := ((163369833067799211053087582153064364851073295793805244794236952307887704470187924353304218879338997 : Rat) / (231 * 2 ^ 320))
def q11EdgeS003G029082F01AtanH2 : Rat := ((134963629180661255433041111755430943037485772455520182569382861659335603877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G029082F01AtanH3 : Rat := ((15937164360224833720514062807131697008931321885911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G029082F01AtanH4 : Rat := ((13175798966011312139123711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G029082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082F01AtanP1 : Rat := ((13598338861067642516025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G029082F01AtanP2 : Rat := ((184914819780422429029641721005024192381800625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G029082F01AtanP3 : Rat := ((2514534379807437907330048746786447416823670516130286756694917515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G029082F01AtanP4 : Rat := ((34193490574426106024172256681511262063644917400799720730124811716840593437211717250390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G029082F01AtanP5 : Rat := ((464974671673768664055539107722179916039157274461788030777596917006724562156344155774478006783005441789072265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G029082F01AtanP6 : Rat := ((6322883147233576395430403321274303989493101319223186888932937024848361204563442652386743449739554718314644259079631478522422119140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G029082F01AtanH6_exact : hsum (-q11EdgeS003G029082F01AtanDown ^ 2) 6 0 = q11EdgeS003G029082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G029082F01AtanDown = N3.frac (116611915605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116611915605 : Int) * (116611915605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13598338861067642516025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F01AtanDown ^ 2) = (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) := pow_two q11EdgeS003G029082F01AtanDown
  have hBridge8 : (q11EdgeS003G029082F01AtanDown ^ 2) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F01AtanDown ^ 2)) = N3.frac (-13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G029082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G029082F01AtanH5_exact : hsum (-q11EdgeS003G029082F01AtanDown ^ 2) 5 1 = q11EdgeS003G029082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G029082F01AtanDown = N3.frac (116611915605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116611915605 : Int) * (116611915605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13598338861067642516025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F01AtanDown ^ 2) = (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) := pow_two q11EdgeS003G029082F01AtanDown
  have hBridge8 : (q11EdgeS003G029082F01AtanDown ^ 2) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F01AtanDown ^ 2)) = N3.frac (-13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13598338861067642516025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F01AtanDown ^ 2)) * q11EdgeS003G029082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082F01AtanDown ^ 2)) * q11EdgeS003G029082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082F01AtanDown ^ 2)) * q11EdgeS003G029082F01AtanH6)) = q11EdgeS003G029082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F01AtanDown ^ 2) 5 0 q11EdgeS003G029082F01AtanH6 q11EdgeS003G029082F01AtanH5 q11EdgeS003G029082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2baf6131817f61aa : q11EdgeS003G029082F01AtanH4 = N3.frac (13175798966011312139123711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G029082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F01AtanH4_exact : hsum (-q11EdgeS003G029082F01AtanDown ^ 2) 4 2 = q11EdgeS003G029082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G029082F01AtanDown = N3.frac (116611915605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116611915605 : Int) * (116611915605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13598338861067642516025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F01AtanDown ^ 2) = (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) := pow_two q11EdgeS003G029082F01AtanDown
  have hBridge8 : (q11EdgeS003G029082F01AtanDown ^ 2) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F01AtanDown ^ 2)) = N3.frac (-13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F01AtanH4 = N3.frac (13175798966011312139123711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2baf6131817f61aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13598338861067642516025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13598338861067642516025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F01AtanDown ^ 2)) * q11EdgeS003G029082F01AtanH5) = N3.frac (-13598338861067642516025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13598338861067642516025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13175798966011312139123711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082F01AtanDown ^ 2)) * q11EdgeS003G029082F01AtanH5)) = N3.frac (13175798966011312139123711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13175798966011312139123711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13175798966011312139123711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082F01AtanDown ^ 2)) * q11EdgeS003G029082F01AtanH5)) = q11EdgeS003G029082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F01AtanDown ^ 2) 4 1 q11EdgeS003G029082F01AtanH5 q11EdgeS003G029082F01AtanH4 q11EdgeS003G029082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2655d0b73e22b6aa : q11EdgeS003G029082F01AtanH3 = N3.frac (15937164360224833720514062807131697008931321885911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G029082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F01AtanH3_exact : hsum (-q11EdgeS003G029082F01AtanDown ^ 2) 3 3 = q11EdgeS003G029082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G029082F01AtanDown = N3.frac (116611915605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116611915605 : Int) * (116611915605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13598338861067642516025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F01AtanDown ^ 2) = (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) := pow_two q11EdgeS003G029082F01AtanDown
  have hBridge8 : (q11EdgeS003G029082F01AtanDown ^ 2) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F01AtanDown ^ 2)) = N3.frac (-13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F01AtanH3 = N3.frac (15937164360224833720514062807131697008931321885911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2655d0b73e22b6aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F01AtanH4 = N3.frac (13175798966011312139123711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2baf6131817f61aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13598338861067642516025 : Int) * (13175798966011312139123711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-19907664345014054246638621821059458183419440975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F01AtanDown ^ 2)) * q11EdgeS003G029082F01AtanH4) = N3.frac (-19907664345014054246638621821059458183419440975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-19907664345014054246638621821059458183419440975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15937164360224833720514062807131697008931321885911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082F01AtanDown ^ 2)) * q11EdgeS003G029082F01AtanH4)) = N3.frac (15937164360224833720514062807131697008931321885911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15937164360224833720514062807131697008931321885911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15937164360224833720514062807131697008931321885911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082F01AtanDown ^ 2)) * q11EdgeS003G029082F01AtanH4)) = q11EdgeS003G029082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F01AtanDown ^ 2) 3 2 q11EdgeS003G029082F01AtanH4 q11EdgeS003G029082F01AtanH3 q11EdgeS003G029082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cc1e1cd74df7666e : q11EdgeS003G029082F01AtanH2 = N3.frac (134963629180661255433041111755430943037485772455520182569382861659335603877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G029082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F01AtanH2_exact : hsum (-q11EdgeS003G029082F01AtanDown ^ 2) 2 4 = q11EdgeS003G029082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G029082F01AtanDown = N3.frac (116611915605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116611915605 : Int) * (116611915605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13598338861067642516025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F01AtanDown ^ 2) = (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) := pow_two q11EdgeS003G029082F01AtanDown
  have hBridge8 : (q11EdgeS003G029082F01AtanDown ^ 2) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F01AtanDown ^ 2)) = N3.frac (-13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F01AtanH2 = N3.frac (134963629180661255433041111755430943037485772455520182569382861659335603877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc1e1cd74df7666e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F01AtanH3 = N3.frac (15937164360224833720514062807131697008931321885911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2655d0b73e22b6aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13598338861067642516025 : Int) * (15937164360224833720514062807131697008931321885911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-216718961454867588974559160354756536246097520780495441196163168039223775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F01AtanDown ^ 2)) * q11EdgeS003G029082F01AtanH3) = N3.frac (-216718961454867588974559160354756536246097520780495441196163168039223775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-216718961454867588974559160354756536246097520780495441196163168039223775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134963629180661255433041111755430943037485772455520182569382861659335603877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082F01AtanDown ^ 2)) * q11EdgeS003G029082F01AtanH3)) = N3.frac (134963629180661255433041111755430943037485772455520182569382861659335603877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134963629180661255433041111755430943037485772455520182569382861659335603877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134963629180661255433041111755430943037485772455520182569382861659335603877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082F01AtanDown ^ 2)) * q11EdgeS003G029082F01AtanH3)) = q11EdgeS003G029082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F01AtanDown ^ 2) 2 3 q11EdgeS003G029082F01AtanH3 q11EdgeS003G029082F01AtanH2 q11EdgeS003G029082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7ebb5dbbdef6e2d4 : q11EdgeS003G029082F01AtanH1 = N3.frac (163369833067799211053087582153064364851073295793805244794236952307887704470187924353304218879338997) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G029082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F01AtanH1_exact : hsum (-q11EdgeS003G029082F01AtanDown ^ 2) 1 5 = q11EdgeS003G029082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G029082F01AtanDown = N3.frac (116611915605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116611915605 : Int) * (116611915605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13598338861067642516025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F01AtanDown ^ 2) = (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) := pow_two q11EdgeS003G029082F01AtanDown
  have hBridge8 : (q11EdgeS003G029082F01AtanDown ^ 2) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F01AtanDown ^ 2)) = N3.frac (-13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F01AtanH1 = N3.frac (163369833067799211053087582153064364851073295793805244794236952307887704470187924353304218879338997) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ebb5dbbdef6e2d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F01AtanH2 = N3.frac (134963629180661255433041111755430943037485772455520182569382861659335603877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc1e1cd74df7666e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13598338861067642516025 : Int) * (134963629180661255433041111755430943037485772455520182569382861659335603877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-367056232703621763776363073997049324444984142552339497228417164807738138307132666154620604925785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F01AtanDown ^ 2)) * q11EdgeS003G029082F01AtanH2) = N3.frac (-367056232703621763776363073997049324444984142552339497228417164807738138307132666154620604925785) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-367056232703621763776363073997049324444984142552339497228417164807738138307132666154620604925785 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163369833067799211053087582153064364851073295793805244794236952307887704470187924353304218879338997 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082F01AtanDown ^ 2)) * q11EdgeS003G029082F01AtanH2)) = N3.frac (163369833067799211053087582153064364851073295793805244794236952307887704470187924353304218879338997) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163369833067799211053087582153064364851073295793805244794236952307887704470187924353304218879338997 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163369833067799211053087582153064364851073295793805244794236952307887704470187924353304218879338997 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082F01AtanDown ^ 2)) * q11EdgeS003G029082F01AtanH2)) = q11EdgeS003G029082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F01AtanDown ^ 2) 1 4 q11EdgeS003G029082F01AtanH2 q11EdgeS003G029082F01AtanH1 q11EdgeS003G029082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4304d7c9706643be : q11EdgeS003G029082F01AtanH0 = N3.frac (198092721162781298868185898982407352311157296169165362196127346342370774818831714212319362134520614613469508171019563680977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G029082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F01AtanH0_exact : hsum (-q11EdgeS003G029082F01AtanDown ^ 2) 0 6 = q11EdgeS003G029082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G029082F01AtanDown = N3.frac (116611915605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116611915605 : Int) * (116611915605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13598338861067642516025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F01AtanDown ^ 2) = (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) := pow_two q11EdgeS003G029082F01AtanDown
  have hBridge8 : (q11EdgeS003G029082F01AtanDown ^ 2) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F01AtanDown ^ 2)) = N3.frac (-13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F01AtanH0 = N3.frac (198092721162781298868185898982407352311157296169165362196127346342370774818831714212319362134520614613469508171019563680977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4304d7c9706643be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F01AtanH1 = N3.frac (163369833067799211053087582153064364851073295793805244794236952307887704470187924353304218879338997) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ebb5dbbdef6e2d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13598338861067642516025 : Int) * (163369833067799211053087582153064364851073295793805244794236952307887704470187924353304218879338997 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-740519449910662535319877261824562012230049878684848291833424111259092076465057774163330068049998407095036070881993308975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F01AtanDown ^ 2)) * q11EdgeS003G029082F01AtanH1) = N3.frac (-740519449910662535319877261824562012230049878684848291833424111259092076465057774163330068049998407095036070881993308975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-740519449910662535319877261824562012230049878684848291833424111259092076465057774163330068049998407095036070881993308975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198092721162781298868185898982407352311157296169165362196127346342370774818831714212319362134520614613469508171019563680977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082F01AtanDown ^ 2)) * q11EdgeS003G029082F01AtanH1)) = N3.frac (198092721162781298868185898982407352311157296169165362196127346342370774818831714212319362134520614613469508171019563680977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198092721162781298868185898982407352311157296169165362196127346342370774818831714212319362134520614613469508171019563680977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198092721162781298868185898982407352311157296169165362196127346342370774818831714212319362134520614613469508171019563680977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082F01AtanDown ^ 2)) * q11EdgeS003G029082F01AtanH1)) = q11EdgeS003G029082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F01AtanDown ^ 2) 0 5 q11EdgeS003G029082F01AtanH1 q11EdgeS003G029082F01AtanH0 q11EdgeS003G029082F01AtanH1_exact hBridge33
theorem q11EdgeS003G029082F01AtanP0_exact : (q11EdgeS003G029082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G029082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G029082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_72b91c108055f242 : q11EdgeS003G029082F01AtanP1 = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G029082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F01AtanP1_exact : (q11EdgeS003G029082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G029082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G029082F01AtanP1 = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_72b91c108055f242
  have hBridge2 : q11EdgeS003G029082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082F01AtanDown = N3.frac (116611915605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116611915605 : Int) * (116611915605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13598338861067642516025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F01AtanDown ^ 2) = (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) := pow_two q11EdgeS003G029082F01AtanDown
  have hBridge10 : (q11EdgeS003G029082F01AtanDown ^ 2) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13598338861067642516025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13598338861067642516025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F01AtanP0 * (q11EdgeS003G029082F01AtanDown ^ 2)) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13598338861067642516025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13598338861067642516025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F01AtanP0 * (q11EdgeS003G029082F01AtanDown ^ 2)) = q11EdgeS003G029082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F01AtanDown ^ 2) 0 q11EdgeS003G029082F01AtanP0 q11EdgeS003G029082F01AtanP1 q11EdgeS003G029082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4cbd63a7b7648a57 : q11EdgeS003G029082F01AtanP2 = N3.frac (184914819780422429029641721005024192381800625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G029082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F01AtanP2_exact : (q11EdgeS003G029082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G029082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G029082F01AtanP2 = N3.frac (184914819780422429029641721005024192381800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4cbd63a7b7648a57
  have hBridge2 : q11EdgeS003G029082F01AtanP1 = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_72b91c108055f242
  have hBridge3 : q11EdgeS003G029082F01AtanDown = N3.frac (116611915605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116611915605 : Int) * (116611915605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13598338861067642516025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F01AtanDown ^ 2) = (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) := pow_two q11EdgeS003G029082F01AtanDown
  have hBridge10 : (q11EdgeS003G029082F01AtanDown ^ 2) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13598338861067642516025 : Int) * (13598338861067642516025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (184914819780422429029641721005024192381800625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F01AtanP1 * (q11EdgeS003G029082F01AtanDown ^ 2)) = N3.frac (184914819780422429029641721005024192381800625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (184914819780422429029641721005024192381800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (184914819780422429029641721005024192381800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F01AtanP1 * (q11EdgeS003G029082F01AtanDown ^ 2)) = q11EdgeS003G029082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F01AtanDown ^ 2) 1 q11EdgeS003G029082F01AtanP1 q11EdgeS003G029082F01AtanP2 q11EdgeS003G029082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f4934d76d5ba9ad6 : q11EdgeS003G029082F01AtanP3 = N3.frac (2514534379807437907330048746786447416823670516130286756694917515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G029082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F01AtanP3_exact : (q11EdgeS003G029082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G029082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G029082F01AtanP3 = N3.frac (2514534379807437907330048746786447416823670516130286756694917515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f4934d76d5ba9ad6
  have hBridge2 : q11EdgeS003G029082F01AtanP2 = N3.frac (184914819780422429029641721005024192381800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4cbd63a7b7648a57
  have hBridge3 : q11EdgeS003G029082F01AtanDown = N3.frac (116611915605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116611915605 : Int) * (116611915605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13598338861067642516025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F01AtanDown ^ 2) = (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) := pow_two q11EdgeS003G029082F01AtanDown
  have hBridge10 : (q11EdgeS003G029082F01AtanDown ^ 2) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (184914819780422429029641721005024192381800625 : Int) * (13598338861067642516025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2514534379807437907330048746786447416823670516130286756694917515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F01AtanP2 * (q11EdgeS003G029082F01AtanDown ^ 2)) = N3.frac (2514534379807437907330048746786447416823670516130286756694917515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2514534379807437907330048746786447416823670516130286756694917515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2514534379807437907330048746786447416823670516130286756694917515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F01AtanP2 * (q11EdgeS003G029082F01AtanDown ^ 2)) = q11EdgeS003G029082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F01AtanDown ^ 2) 2 q11EdgeS003G029082F01AtanP2 q11EdgeS003G029082F01AtanP3 q11EdgeS003G029082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5a79780b117f9621 : q11EdgeS003G029082F01AtanP4 = N3.frac (34193490574426106024172256681511262063644917400799720730124811716840593437211717250390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G029082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F01AtanP4_exact : (q11EdgeS003G029082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G029082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G029082F01AtanP4 = N3.frac (34193490574426106024172256681511262063644917400799720730124811716840593437211717250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a79780b117f9621
  have hBridge2 : q11EdgeS003G029082F01AtanP3 = N3.frac (2514534379807437907330048746786447416823670516130286756694917515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f4934d76d5ba9ad6
  have hBridge3 : q11EdgeS003G029082F01AtanDown = N3.frac (116611915605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116611915605 : Int) * (116611915605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13598338861067642516025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F01AtanDown ^ 2) = (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) := pow_two q11EdgeS003G029082F01AtanDown
  have hBridge10 : (q11EdgeS003G029082F01AtanDown ^ 2) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2514534379807437907330048746786447416823670516130286756694917515625 : Int) * (13598338861067642516025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (34193490574426106024172256681511262063644917400799720730124811716840593437211717250390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F01AtanP3 * (q11EdgeS003G029082F01AtanDown ^ 2)) = N3.frac (34193490574426106024172256681511262063644917400799720730124811716840593437211717250390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34193490574426106024172256681511262063644917400799720730124811716840593437211717250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (34193490574426106024172256681511262063644917400799720730124811716840593437211717250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F01AtanP3 * (q11EdgeS003G029082F01AtanDown ^ 2)) = q11EdgeS003G029082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F01AtanDown ^ 2) 3 q11EdgeS003G029082F01AtanP3 q11EdgeS003G029082F01AtanP4 q11EdgeS003G029082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6120d7d13a0256b7 : q11EdgeS003G029082F01AtanP5 = N3.frac (464974671673768664055539107722179916039157274461788030777596917006724562156344155774478006783005441789072265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G029082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F01AtanP5_exact : (q11EdgeS003G029082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G029082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G029082F01AtanP5 = N3.frac (464974671673768664055539107722179916039157274461788030777596917006724562156344155774478006783005441789072265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6120d7d13a0256b7
  have hBridge2 : q11EdgeS003G029082F01AtanP4 = N3.frac (34193490574426106024172256681511262063644917400799720730124811716840593437211717250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a79780b117f9621
  have hBridge3 : q11EdgeS003G029082F01AtanDown = N3.frac (116611915605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116611915605 : Int) * (116611915605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13598338861067642516025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F01AtanDown ^ 2) = (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) := pow_two q11EdgeS003G029082F01AtanDown
  have hBridge10 : (q11EdgeS003G029082F01AtanDown ^ 2) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34193490574426106024172256681511262063644917400799720730124811716840593437211717250390625 : Int) * (13598338861067642516025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (464974671673768664055539107722179916039157274461788030777596917006724562156344155774478006783005441789072265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F01AtanP4 * (q11EdgeS003G029082F01AtanDown ^ 2)) = N3.frac (464974671673768664055539107722179916039157274461788030777596917006724562156344155774478006783005441789072265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (464974671673768664055539107722179916039157274461788030777596917006724562156344155774478006783005441789072265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (464974671673768664055539107722179916039157274461788030777596917006724562156344155774478006783005441789072265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F01AtanP4 * (q11EdgeS003G029082F01AtanDown ^ 2)) = q11EdgeS003G029082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F01AtanDown ^ 2) 4 q11EdgeS003G029082F01AtanP4 q11EdgeS003G029082F01AtanP5 q11EdgeS003G029082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fb9c972dbd2b556c : q11EdgeS003G029082F01AtanP6 = N3.frac (6322883147233576395430403321274303989493101319223186888932937024848361204563442652386743449739554718314644259079631478522422119140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G029082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F01AtanP6_exact : (q11EdgeS003G029082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G029082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G029082F01AtanP6 = N3.frac (6322883147233576395430403321274303989493101319223186888932937024848361204563442652386743449739554718314644259079631478522422119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fb9c972dbd2b556c
  have hBridge2 : q11EdgeS003G029082F01AtanP5 = N3.frac (464974671673768664055539107722179916039157274461788030777596917006724562156344155774478006783005441789072265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6120d7d13a0256b7
  have hBridge3 : q11EdgeS003G029082F01AtanDown = N3.frac (116611915605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116611915605 : Int) * (116611915605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13598338861067642516025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F01AtanDown ^ 2) = (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanDown) := pow_two q11EdgeS003G029082F01AtanDown
  have hBridge10 : (q11EdgeS003G029082F01AtanDown ^ 2) = N3.frac (13598338861067642516025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (464974671673768664055539107722179916039157274461788030777596917006724562156344155774478006783005441789072265625 : Int) * (13598338861067642516025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6322883147233576395430403321274303989493101319223186888932937024848361204563442652386743449739554718314644259079631478522422119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F01AtanP5 * (q11EdgeS003G029082F01AtanDown ^ 2)) = N3.frac (6322883147233576395430403321274303989493101319223186888932937024848361204563442652386743449739554718314644259079631478522422119140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6322883147233576395430403321274303989493101319223186888932937024848361204563442652386743449739554718314644259079631478522422119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6322883147233576395430403321274303989493101319223186888932937024848361204563442652386743449739554718314644259079631478522422119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F01AtanP5 * (q11EdgeS003G029082F01AtanDown ^ 2)) = q11EdgeS003G029082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F01AtanDown ^ 2) 5 q11EdgeS003G029082F01AtanP5 q11EdgeS003G029082F01AtanP6 q11EdgeS003G029082F01AtanP5_exact hBridge19
def q11EdgeS003G029082F01AtanSeries : QI := ⟨((363039978586646970707247500509132546897658239952294588858292307404668943398128076984840673527180412849136911489488206764076826485313591111411529318640623381855 : Rat) / (1001 * 2 ^ 520)), ((363039978589885388827569412437121848270842938253382129787116056665461273599483419215644461593499889821266666541781721096132364842937920076038138312146770629281 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G029082F01AtanShifted : QI := ⟨((363039978586646970707247500509132546897658239952294588858292307404668943398128076984840673527180412849136911489488206764076826485313591111411529318640623381855 : Rat) / (1001 * 2 ^ 520)), ((363039978589885388827569412437121848270842938253382129787116056665461273599483419215644461593499889821266666541781721096132364842937920076038138312146770629281 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G029082F01AtanPositive : QI := ⟨((480074986958137295598332578785483884496783017479817374299827511808151467087400273929496797202313901589219700284735511385423975373091875740293452419738508348219857601442437423 : Rat) / (95462799072265625 * 2 ^ 520)), ((480074986958446135218684472026647724999038162080760818309135421878513648940538719501149744616976464078020365239211753866263344419959390332641980973555822319602663092489201361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G029082F01AtanValue : QI := ⟨((100683200697 : Rat) / 68719476736), ((805465605577 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4578b491213c9324 : q11EdgeS003G029082F01AtanSeries.lo = N3.frac (363039978586646970707247500509132546897658239952294588858292307404668943398128076984840673527180412849136911489488206764076826485313591111411529318640623381855) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c7d26c2ee215cbd : q11EdgeS003G029082F01AtanSeries.hi = N3.frac (363039978589885388827569412437121848270842938253382129787116056665461273599483419215644461593499889821266666541781721096132364842937920076038138312146770629281) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F01AtanSeries_exact : atser q11EdgeS003G029082F01AtanRatio = q11EdgeS003G029082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G029082F01AtanRatio q11EdgeS003G029082F01AtanDown q11EdgeS003G029082F01AtanUp q11EdgeS003G029082F01AtanH0 q11EdgeS003G029082F01AtanP6 q11EdgeS003G029082F01AtanSeries
    q11EdgeS003G029082F01AtanDown_exact q11EdgeS003G029082F01AtanUp_exact q11EdgeS003G029082F01AtanH0_exact q11EdgeS003G029082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F01AtanDown = N3.frac (116611915605) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G029082F01AtanUp = N3.frac (58305957803) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G029082F01AtanH0 = N3.frac (198092721162781298868185898982407352311157296169165362196127346342370774818831714212319362134520614613469508171019563680977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4304d7c9706643be
  have hBridge7 : q11EdgeS003G029082F01AtanP6 = N3.frac (6322883147233576395430403321274303989493101319223186888932937024848361204563442652386743449739554718314644259079631478522422119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fb9c972dbd2b556c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (116611915605 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116611915605 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G029082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (116611915605 : Int) * (198092721162781298868185898982407352311157296169165362196127346342370774818831714212319362134520614613469508171019563680977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (23099971682199050290689176071587541547440176320758701019704059569509146228792063022424464508538150568438635983079791266770013067946085 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanH0) = N3.frac (23099971682199050290689176071587541547440176320758701019704059569509146228792063022424464508538150568438635983079791266770013067946085) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (116611915605 : Int) * (6322883147233576395430403321274303989493101319223186888932937024848361204563442652386743449739554718314644259079631478522422119140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (737323515945478599846250299751550837877884337766968433651390160846396884709108315448380278981815514042386844175391740947958058257411817626953125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanP6) = N3.frac (737323515945478599846250299751550837877884337766968433651390160846396884709108315448380278981815514042386844175391740947958058257411817626953125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (737323515945478599846250299751550837877884337766968433651390160846396884709108315448380278981815514042386844175391740947958058257411817626953125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (737323515945478599846250299751550837877884337766968433651390160846396884709108315448380278981815514042386844175391740947958058257411817626953125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanP6) / (13 : Rat)) = N3.frac (737323515945478599846250299751550837877884337766968433651390160846396884709108315448380278981815514042386844175391740947958058257411817626953125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((23099971682199050290689176071587541547440176320758701019704059569509146228792063022424464508538150568438635983079791266770013067946085 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (737323515945478599846250299751550837877884337766968433651390160846396884709108315448380278981815514042386844175391740947958058257411817626953125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (363039978586646970707247500509132546897658239952294588858292307404668943398128076984840673527180412849136911489488206764076826485313591111411529318640623381855 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanH0) - ((q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanP6) / (13 : Rat))) = N3.frac (363039978586646970707247500509132546897658239952294588858292307404668943398128076984840673527180412849136911489488206764076826485313591111411529318640623381855) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((23099971682199050290689176071587541547440176320758701019704059569509146228792063022424464508538150568438635983079791266770013067946085 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (737323515945478599846250299751550837877884337766968433651390160846396884709108315448380278981815514042386844175391740947958058257411817626953125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (363039978586760518528703104213508869443819978781327783046308420543451257482898422105085876207759463412100111078650734338079836813419576652383170738555174163105 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanH0) + ((q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanP6) / (13 : Rat))) = N3.frac (363039978586760518528703104213508869443819978781327783046308420543451257482898422105085876207759463412100111078650734338079836813419576652383170738555174163105) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((58305957803 : Int) * 1099511627776 - (116611915605 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G029082F01AtanUp - q11EdgeS003G029082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((363039978586760518528703104213508869443819978781327783046308420543451257482898422105085876207759463412100111078650734338079836813419576652383170738555174163105 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (363039978589885388827569412437121848270842938253382129787116056665461273599483419215644461593499889821266666541781721096132364842937920076038138312146770629281 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanH0) + ((q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G029082F01AtanUp - q11EdgeS003G029082F01AtanDown)) = N3.frac (363039978589885388827569412437121848270842938253382129787116056665461273599483419215644461593499889821266666541781721096132364842937920076038138312146770629281) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G029082F01AtanSeries.lo = N3.frac (363039978586646970707247500509132546897658239952294588858292307404668943398128076984840673527180412849136911489488206764076826485313591111411529318640623381855) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4578b491213c9324
  have hBridge52 : q11EdgeS003G029082F01AtanSeries.hi = N3.frac (363039978589885388827569412437121848270842938253382129787116056665461273599483419215644461593499889821266666541781721096132364842937920076038138312146770629281) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c7d26c2ee215cbd
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (363039978586646970707247500509132546897658239952294588858292307404668943398128076984840673527180412849136911489488206764076826485313591111411529318640623381855 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (363039978586646970707247500509132546897658239952294588858292307404668943398128076984840673527180412849136911489488206764076826485313591111411529318640623381855 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanH0) - ((q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanP6) / (13 : Rat))) = q11EdgeS003G029082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (363039978589885388827569412437121848270842938253382129787116056665461273599483419215644461593499889821266666541781721096132364842937920076038138312146770629281 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (363039978589885388827569412437121848270842938253382129787116056665461273599483419215644461593499889821266666541781721096132364842937920076038138312146770629281 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanH0) + ((q11EdgeS003G029082F01AtanDown * q11EdgeS003G029082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G029082F01AtanUp - q11EdgeS003G029082F01AtanDown)) = q11EdgeS003G029082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_74fbe2c0b048a9b4 : q11EdgeS003G029082F01AtanShifted.lo = N3.frac (363039978586646970707247500509132546897658239952294588858292307404668943398128076984840673527180412849136911489488206764076826485313591111411529318640623381855) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4f926dfe2c73ed4 : q11EdgeS003G029082F01AtanShifted.hi = N3.frac (363039978589885388827569412437121848270842938253382129787116056665461273599483419215644461593499889821266666541781721096132364842937920076038138312146770629281) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F01AtanShifted_exact : atanS q11EdgeS003G029082F01AtanReduced = q11EdgeS003G029082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G029082F01AtanReduced q11EdgeS003G029082F01AtanRatio q11EdgeS003G029082F01AtanIndex q11EdgeS003G029082F01AtanSeries q11EdgeS003G029082F01AtanShifted
    q11EdgeS003G029082F01AtanIndex_exact q11EdgeS003G029082F01AtanRatio_exact q11EdgeS003G029082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F01AtanSeries.lo = N3.frac (363039978586646970707247500509132546897658239952294588858292307404668943398128076984840673527180412849136911489488206764076826485313591111411529318640623381855) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4578b491213c9324
  have hBridge5 : q11EdgeS003G029082F01AtanSeries.hi = N3.frac (363039978589885388827569412437121848270842938253382129787116056665461273599483419215644461593499889821266666541781721096132364842937920076038138312146770629281) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c7d26c2ee215cbd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (363039978586646970707247500509132546897658239952294588858292307404668943398128076984840673527180412849136911489488206764076826485313591111411529318640623381855 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (363039978586646970707247500509132546897658239952294588858292307404668943398128076984840673527180412849136911489488206764076826485313591111411529318640623381855 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G029082F01AtanSeries.lo) = N3.frac (363039978586646970707247500509132546897658239952294588858292307404668943398128076984840673527180412849136911489488206764076826485313591111411529318640623381855) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (363039978589885388827569412437121848270842938253382129787116056665461273599483419215644461593499889821266666541781721096132364842937920076038138312146770629281 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (363039978589885388827569412437121848270842938253382129787116056665461273599483419215644461593499889821266666541781721096132364842937920076038138312146770629281 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G029082F01AtanSeries.hi) = N3.frac (363039978589885388827569412437121848270842938253382129787116056665461273599483419215644461593499889821266666541781721096132364842937920076038138312146770629281) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G029082F01AtanShifted.lo = N3.frac (363039978586646970707247500509132546897658239952294588858292307404668943398128076984840673527180412849136911489488206764076826485313591111411529318640623381855) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74fbe2c0b048a9b4
  have hBridge17 : q11EdgeS003G029082F01AtanShifted.hi = N3.frac (363039978589885388827569412437121848270842938253382129787116056665461273599483419215644461593499889821266666541781721096132364842937920076038138312146770629281) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4f926dfe2c73ed4
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (363039978586646970707247500509132546897658239952294588858292307404668943398128076984840673527180412849136911489488206764076826485313591111411529318640623381855 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (363039978586646970707247500509132546897658239952294588858292307404668943398128076984840673527180412849136911489488206764076826485313591111411529318640623381855 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G029082F01AtanSeries.lo) = q11EdgeS003G029082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (363039978589885388827569412437121848270842938253382129787116056665461273599483419215644461593499889821266666541781721096132364842937920076038138312146770629281 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (363039978589885388827569412437121848270842938253382129787116056665461273599483419215644461593499889821266666541781721096132364842937920076038138312146770629281 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G029082F01AtanSeries.hi) = q11EdgeS003G029082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G029082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_67684a6dc927bd90 : q11EdgeS003G029082F01AtanPositive.lo = N3.frac (480074986958137295598332578785483884496783017479817374299827511808151467087400273929496797202313901589219700284735511385423975373091875740293452419738508348219857601442437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d100d704ad1422e0 : q11EdgeS003G029082F01AtanPositive.hi = N3.frac (480074986958446135218684472026647724999038162080760818309135421878513648940538719501149744616976464078020365239211753866263344419959390332641980973555822319602663092489201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F01AtanPositive_exact : atanP q11EdgeS003G029082F01AtanMagnitude = q11EdgeS003G029082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G029082F01AtanMagnitude q11EdgeS003G029082F01AtanReduced q11EdgeS003G029082F01AtanShifted q11EdgeS003G029082F01AtanPositive
    q11EdgeS003G029082F01AtanReduced_exact q11EdgeS003G029082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F01AtanMagnitude = N3.frac (19758049099678312540429) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (1 : Int) * 2095497579050000000000 < (19758049099678312540429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17662551520628312540428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G029082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G029082F01AtanShifted.lo = N3.frac (363039978586646970707247500509132546897658239952294588858292307404668943398128076984840673527180412849136911489488206764076826485313591111411529318640623381855) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74fbe2c0b048a9b4
  have hBridge24 : q11EdgeS003G029082F01AtanShifted.hi = N3.frac (363039978589885388827569412437121848270842938253382129787116056665461273599483419215644461593499889821266666541781721096132364842937920076038138312146770629281) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4f926dfe2c73ed4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (363039978589885388827569412437121848270842938253382129787116056665461273599483419215644461593499889821266666541781721096132364842937920076038138312146770629281 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (480074986958137295598332578785483884496783017479817374299827511808151467087400273929496797202313901589219700284735511385423975373091875740293452419738508348219857601442437423 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082F01AtanShifted.hi) = N3.frac (480074986958137295598332578785483884496783017479817374299827511808151467087400273929496797202313901589219700284735511385423975373091875740293452419738508348219857601442437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (363039978586646970707247500509132546897658239952294588858292307404668943398128076984840673527180412849136911489488206764076826485313591111411529318640623381855 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (480074986958446135218684472026647724999038162080760818309135421878513648940538719501149744616976464078020365239211753866263344419959390332641980973555822319602663092489201361 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082F01AtanShifted.lo) = N3.frac (480074986958446135218684472026647724999038162080760818309135421878513648940538719501149744616976464078020365239211753866263344419959390332641980973555822319602663092489201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G029082F01AtanPositive.lo = N3.frac (480074986958137295598332578785483884496783017479817374299827511808151467087400273929496797202313901589219700284735511385423975373091875740293452419738508348219857601442437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67684a6dc927bd90
  have hBridge46 : q11EdgeS003G029082F01AtanPositive.hi = N3.frac (480074986958446135218684472026647724999038162080760818309135421878513648940538719501149744616976464078020365239211753866263344419959390332641980973555822319602663092489201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d100d704ad1422e0
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (480074986958137295598332578785483884496783017479817374299827511808151467087400273929496797202313901589219700284735511385423975373091875740293452419738508348219857601442437423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (480074986958137295598332578785483884496783017479817374299827511808151467087400273929496797202313901589219700284735511385423975373091875740293452419738508348219857601442437423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082F01AtanShifted.hi) = q11EdgeS003G029082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (480074986958446135218684472026647724999038162080760818309135421878513648940538719501149744616976464078020365239211753866263344419959390332641980973555822319602663092489201361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (480074986958446135218684472026647724999038162080760818309135421878513648940538719501149744616976464078020365239211753866263344419959390332641980973555822319602663092489201361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082F01AtanShifted.lo) = q11EdgeS003G029082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G029082F01AtanValue_exact : atanI q11EdgeS003G029082F01AtanArgument = q11EdgeS003G029082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G029082F01AtanArgument q11EdgeS003G029082F01AtanMagnitude q11EdgeS003G029082F01AtanPositive q11EdgeS003G029082F01AtanValue
    q11EdgeS003G029082F01AtanMagnitude_exact q11EdgeS003G029082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F01AtanArgument = N3.frac (19758049099678312540429) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (0 : Int) * 2095497579050000000000 ≤ (19758049099678312540429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19758049099678312540429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G029082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082F01AtanPositive.lo = N3.frac (480074986958137295598332578785483884496783017479817374299827511808151467087400273929496797202313901589219700284735511385423975373091875740293452419738508348219857601442437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67684a6dc927bd90
  have hBridge10 : q11EdgeS003G029082F01AtanPositive.hi = N3.frac (480074986958446135218684472026647724999038162080760818309135421878513648940538719501149744616976464078020365239211753866263344419959390332641980973555822319602663092489201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d100d704ad1422e0
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1610931211152 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (480074986958137295598332578785483884496783017479817374299827511808151467087400273929496797202313901589219700284735511385423975373091875740293452419738508348219857601442437423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 57001587651714136465430321359036154774631225329935749179852514846666250657790492622665507363208223757200883702596930264703390223411265263410012768473348088901416527748661248 rfl
  have hInt13 : (480074986958137295598332578785483884496783017479817374299827511808151467087400273929496797202313901589219700284735511385423975373091875740293452419738508348219857601442437423 : Int) * 1099511627776 < ((1610931211152 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 270664812198689664722889967293406520362254643478975036247424951099756742362317430321149828878614782373602873378571832843319257156831862581228172843223189511098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G029082F01AtanPositive.lo) = N3.frac (1610931211152) 1099511627776 := root129_rdn_cert (1610931211152 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1610931211154 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (480074986958446135218684472026647724999038162080760818309135421878513648940538719501149744616976464078020365239211753866263344419959390332641980973555822319602663092489201361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 68907941496142330792536832052784918691329424510680860409120312115423722412193624522615102949922111713767434249203318662771346091731842344861930363952357567319828135344603135 rfl
  have hInt17 : (480074986958446135218684472026647724999038162080760818309135421878513648940538719501149744616976464078020365239211753866263344419959390332641980973555822319602663092489201361 : Int) * 1099511627776 ≤ (1610931211154 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 258758458354261470395783456599657756445556444298229925018157153830999270607914298421200233291900894417036322831965444445251301288511285499776255247744180032680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G029082F01AtanPositive.hi) = N3.frac (1610931211154) 1099511627776 := root129_rup_cert (1610931211154 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G029082F01AtanValue.lo = N3.frac (100683200697) (68719476736) := rfl
  have hBridge20 : q11EdgeS003G029082F01AtanValue.hi = N3.frac (805465605577) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1610931211152 : Int) * 68719476736 = (100683200697 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G029082F01AtanPositive.lo) = q11EdgeS003G029082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1610931211154 : Int) * 549755813888 = (805465605577 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G029082F01AtanPositive.hi) = q11EdgeS003G029082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G029082F01 : EV := ⟨⟨((1055547939379 : Rat) / 549755813888), ((1055547939383 : Rat) / 549755813888)⟩, ⟨((2961580241631 : Rat) / 2199023255552), ((1480790120817 : Rat) / 1099511627776)⟩, ⟨((100683200697 : Rat) / 68719476736), ((805465605577 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G029082F01AtU_exact : edge q11EdgeS003G029082F01U q11EdgeS003G029082Y = q11EdgeS003G029082F01 := by
  refine q11Edge082_exact q11EdgeS003G029082F01U q11EdgeS003G029082Y q11EdgeS003G029082F01LogArgument q11EdgeS003G029082F01AtanArgument q11EdgeS003G029082F01LogValue q11EdgeS003G029082F01AtanValue q11EdgeS003G029082F01
    q11EdgeS003G029082F01LogArgument_exact q11EdgeS003G029082F01AtanArgument_exact q11EdgeS003G029082F01LogValue_exact q11EdgeS003G029082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F01U = N3.frac (19758049099678312540429) (5167468587700631605000) := rfl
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
  have hInt18 : (0 : Int) * 5167468587700631605000 ≤ (19758049099678312540429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19758049099678312540429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G029082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1033493717540126321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033493717540126320 rfl
  have hInt22 : (0 : Int) * 1033493717540126321 ≤ (419099515810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419099515810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G029082F01LogValue.lo = N3.frac (2961580241631) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G029082F01LogValue.hi = N3.frac (1480790120817) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2961580241631 : Int) * (2199023255552 : Int) = (2961580241631 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F01LogValue.lo) = N3.frac (2961580241631) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1480790120817 : Int) * (1099511627776 : Int) = (1480790120817 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F01LogValue.hi) = N3.frac (1480790120817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G029082F01AtanValue.lo = N3.frac (100683200697) (68719476736) := rfl
  have hBridge37 : q11EdgeS003G029082F01AtanValue.hi = N3.frac (805465605577) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2961580241631 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (762556986079 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F01LogValue.lo) - (1 : Rat)) = N3.frac (762556986079) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19758049099678312540429 : Int) * (762556986079 : Int) * (11363383596688138537993722920960000 : Int) = (15066638372251593459270128077687891 : Int) * 5167468587700631605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F01LogValue.lo) - (1 : Rat))) = N3.frac (15066638372251593459270128077687891) (11363383596688138537993722920960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (554852714682038014550474752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (419099515810000000 : Int) * (100683200697 : Int) * (554852714682038014550474752 : Int) = (329658442674326207184140625 : Int) * 1033493717540126321 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS003G029082Y * q11EdgeS003G029082F01AtanValue.lo) = N3.frac (329658442674326207184140625) (554852714682038014550474752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (554852714682038014550474752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15066638372251593459270128077687891 : Int) * 554852714682038014550474752 + (329658442674326207184140625 : Int) * 11363383596688138537993722920960000) * (11363383596688138537993722920960000 : Int) = (21818043278221794182401328077687891 : Int) * 11363383596688138537993722920960000 * 554852714682038014550474752 := rfl
  have hBridge57 : ((q11EdgeS003G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F01AtanValue.lo)) = N3.frac (21818043278221794182401328077687891) (11363383596688138537993722920960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1480790120817 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (381278493041 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F01LogValue.hi) - (1 : Rat)) = N3.frac (381278493041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5681691798344069268996861460480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19758049099678312540429 : Int) * (381278493041 : Int) * (5681691798344069268996861460480000 : Int) = (7533319186155433803284581507654589 : Int) * 5167468587700631605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F01LogValue.hi) - (1 : Rat))) = N3.frac (7533319186155433803284581507654589) (5681691798344069268996861460480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (419099515810000000 : Int) * (805465605577 : Int) * (4438821717456304116403798016 : Int) = (2637267541397883872440390625 : Int) * 1033493717540126321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G029082Y * q11EdgeS003G029082F01AtanValue.hi) = N3.frac (2637267541397883872440390625) (4438821717456304116403798016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5681691798344069268996861460480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5681691798344069268996861460480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7533319186155433803284581507654589 : Int) * 4438821717456304116403798016 + (2637267541397883872440390625 : Int) * 5681691798344069268996861460480000) * (5681691798344069268996861460480000 : Int) = (10909021639144725160008281507654589 : Int) * 5681691798344069268996861460480000 * 4438821717456304116403798016 := rfl
  have hBridge77 : ((q11EdgeS003G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F01AtanValue.hi)) = N3.frac (10909021639144725160008281507654589) (5681691798344069268996861460480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11363383596688138537993722920960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2111095878758 : Int) * 11363383596688138537993722920960000 ≤ (21818043278221794182401328077687891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10271686910227427090808242926780416 rfl
  have hInt80 : (21818043278221794182401328077687891 : Int) * 1099511627776 < ((2111095878758 : Int)+1) * 11363383596688138537993722920960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1091696686460711447185479994179583 rfl
  have hBridge81 : (rdn ((q11EdgeS003G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F01AtanValue.lo))) = N3.frac (2111095878758) 1099511627776 := root129_rdn_cert (2111095878758 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5681691798344069268996861460480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2111095878766 : Int)-1) * 5681691798344069268996861460480000 < (10909021639144725160008281507654589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2558355865887243182749636639064063 rfl
  have hInt84 : (10909021639144725160008281507654589 : Int) * 1099511627776 ≤ (2111095878766 : Int) * 5681691798344069268996861460480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3123335932456826086247224821415936 rfl
  have hBridge85 : (rup ((q11EdgeS003G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F01AtanValue.hi))) = N3.frac (2111095878766) 1099511627776 := root129_rup_cert (2111095878766 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G029082F01.g.lo = N3.frac (1055547939379) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2111095878758 : Int) * 549755813888 = (1055547939379 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F01AtanValue.lo))) = q11EdgeS003G029082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G029082F01.g.hi = N3.frac (1055547939383) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2111095878766 : Int) * 549755813888 = (1055547939383 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F01AtanValue.hi))) = q11EdgeS003G029082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G029082F01.l.lo = N3.frac (2961580241631) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2961580241631 : Int) * 2199023255552 = (2961580241631 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F01LogValue.lo) = q11EdgeS003G029082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G029082F01.l.hi = N3.frac (1480790120817) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1480790120817 : Int) * 1099511627776 = (1480790120817 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F01LogValue.hi) = q11EdgeS003G029082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G029082F01.a.lo = N3.frac (100683200697) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100683200697 : Int) * 68719476736 = (100683200697 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS003G029082F01AtanValue.lo = q11EdgeS003G029082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G029082F01.a.hi = N3.frac (805465605577) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (805465605577 : Int) * 549755813888 = (805465605577 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G029082F01AtanValue.hi = q11EdgeS003G029082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G029082F01_exact : edge (q11EdgeS003G029082X + frequencyEdge 1) q11EdgeS003G029082Y = q11EdgeS003G029082F01 := by
  rw [q11EdgeS003G029082F01U_exact]
  exact q11EdgeS003G029082F01AtU_exact

end Li2Lean.P0.Q11Data
end
