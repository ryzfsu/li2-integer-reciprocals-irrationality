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
def q11EdgeS003G029082P08U : Rat := ((5547510483501575626679 : Rat) / 5167468587700631605000)
def q11EdgeS003G029082P08LogArgument : Rat := ((35165982668364296382192172061192431576569041 : Rat) / 26702731604872760189284668915924876025000000)
def q11EdgeS003G029082P08AtanArgument : Rat := ((5547510483501575626679 : Rat) / 2095497579050000000000)
theorem q11EdgeS003G029082P08U_exact : q11EdgeS003G029082X - pinnedEdge 8 = q11EdgeS003G029082P08U := by
  have hBridge1 : q11EdgeS003G029082X = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12006846218127365132929 : Int) * 32 - (40 : Int) * 5167468587700631605000) * (5167468587700631605000 : Int) = (5547510483501575626679 : Int) * 5167468587700631605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G029082X - pinnedEdge 8) = N3.frac (5547510483501575626679) (5167468587700631605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G029082P08U = N3.frac (5547510483501575626679) (5167468587700631605000) := rfl
  have hInt9 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5547510483501575626679 : Int) * 5167468587700631605000 = (5547510483501575626679 : Int) * 5167468587700631605000 := rfl
  have hBridge12 : (q11EdgeS003G029082X - pinnedEdge 8) = q11EdgeS003G029082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G029082P08LogArgument_exact : q11EdgeS003G029082P08U ^ 2 + q11EdgeS003G029082Y ^ 2 = q11EdgeS003G029082P08LogArgument := by
  have hBridge1 : q11EdgeS003G029082P08U = N3.frac (5547510483501575626679) (5167468587700631605000) := rfl
  have hInt2 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5547510483501575626679 : Int) * (5547510483501575626679 : Int) * (26702731604872760189284668915924876025000000 : Int) = (30774872564559885383289672061192431576569041 : Int) * 5167468587700631605000 * 5167468587700631605000 := rfl
  have hBridge6 : (q11EdgeS003G029082P08U * q11EdgeS003G029082P08U) = N3.frac (30774872564559885383289672061192431576569041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P08U ^ 2) = (q11EdgeS003G029082P08U * q11EdgeS003G029082P08U) := pow_two q11EdgeS003G029082P08U
  have hBridge8 : (q11EdgeS003G029082P08U ^ 2) = N3.frac (30774872564559885383289672061192431576569041) (26702731604872760189284668915924876025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((30774872564559885383289672061192431576569041 : Int) * 1068109264194910407571386756636995041 + (175644404152176439956100000000000000 : Int) * 26702731604872760189284668915924876025000000) * (26702731604872760189284668915924876025000000 : Int) = (35165982668364296382192172061192431576569041 : Int) * 26702731604872760189284668915924876025000000 * 1068109264194910407571386756636995041 := rfl
  have hBridge21 : ((q11EdgeS003G029082P08U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = N3.frac (35165982668364296382192172061192431576569041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G029082P08LogArgument = N3.frac (35165982668364296382192172061192431576569041) (26702731604872760189284668915924876025000000) := rfl
  have hInt23 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35165982668364296382192172061192431576569041 : Int) * 26702731604872760189284668915924876025000000 = (35165982668364296382192172061192431576569041 : Int) * 26702731604872760189284668915924876025000000 := rfl
  have hBridge26 : ((q11EdgeS003G029082P08U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = q11EdgeS003G029082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G029082P08AtanArgument_exact : q11EdgeS003G029082P08U / q11EdgeS003G029082Y = q11EdgeS003G029082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G029082P08U = N3.frac (5547510483501575626679) (5167468587700631605000) := rfl
  have hBridge2 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (419099515810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5547510483501575626679 : Int) * 1033493717540126321 * (2095497579050000000000 : Int) = (5547510483501575626679 : Int) * 5167468587700631605000 * (419099515810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G029082P08U / q11EdgeS003G029082Y) = N3.frac (5547510483501575626679) (2095497579050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G029082P08AtanArgument = N3.frac (5547510483501575626679) (2095497579050000000000) := rfl
  have hInt10 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5547510483501575626679 : Int) * 2095497579050000000000 = (5547510483501575626679 : Int) * 2095497579050000000000 := rfl
  have hBridge13 : (q11EdgeS003G029082P08U / q11EdgeS003G029082Y) = q11EdgeS003G029082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G029082P08LogK : Int := 0
def q11EdgeS003G029082P08LogDown : Rat := ((1447994438103 : Rat) / 1099511627776)
def q11EdgeS003G029082P08LogUp : Rat := ((180999304763 : Rat) / 137438953472)
def q11EdgeS003G029082P08LogY : Rat := ((348482810327 : Rat) / 2547506065879)
theorem q11EdgeS003G029082P08LogK_exact : logRed q11EdgeS003G029082P08LogArgument = q11EdgeS003G029082P08LogK := by
  have hBridge1 : q11EdgeS003G029082P08LogArgument = N3.frac (35165982668364296382192172061192431576569041) (26702731604872760189284668915924876025000000) := rfl
  have hInt2 : (26702731604872760189284668915924876025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4515201982861990295347435256516719721151439 : Int) * 35165982668364296382192172061192431576569041 + (5946264862450032370946905615434221342767104 : Int) * 26702731604872760189284668915924876025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G029082P08LogArgument.num = (35165982668364296382192172061192431576569041 : Int) ∧ q11EdgeS003G029082P08LogArgument.den = (26702731604872760189284668915924876025000000 : Nat) := N3.canonical hInt2 (-4515201982861990295347435256516719721151439) (5946264862450032370946905615434221342767104) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 35165982668364296382192172061192431576569041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (35165982668364296382192172061192431576569041 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 35165982668364296382192172061192431576569041 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26702731604872760189284668915924876025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26702731604872760189284668915924876025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26702731604872760189284668915924876025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35165982668364296382192172061192431576569041 : Int) * 1 * (26702731604872760189284668915924876025000000 : Int) = (35165982668364296382192172061192431576569041 : Int) * 26702731604872760189284668915924876025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G029082P08LogArgument / pow2z (0 : Int)) = N3.frac (35165982668364296382192172061192431576569041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (26702731604872760189284668915924876025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26702731604872760189284668915924876024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (35165982668364296382192172061192431576569041 : Int) * 3 ≤ (4 : Int) * 26702731604872760189284668915924876025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1312978414398151610562159480122209370292877 rfl
  have hBridge42 : (q11EdgeS003G029082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (26702731604872760189284668915924876025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26702731604872760189284668915924876024999999 rfl
  have hInt45 : (2 : Int) * 26702731604872760189284668915924876025000000 ≤ (35165982668364296382192172061192431576569041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52092484795347368768007178351727542679707123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G029082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G029082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G029082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 35165982668364296382192172061192431576569041 : Int) - (Nat.log2 26702731604872760189284668915924876025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G029082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G029082P08LogDown_exact : rdn (q11EdgeS003G029082P08LogArgument / pow2z q11EdgeS003G029082P08LogK) = q11EdgeS003G029082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G029082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G029082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P08LogArgument = N3.frac (35165982668364296382192172061192431576569041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35165982668364296382192172061192431576569041 : Int) * 1 * (26702731604872760189284668915924876025000000 : Int) = (35165982668364296382192172061192431576569041 : Int) * 26702731604872760189284668915924876025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P08LogArgument / pow2z q11EdgeS003G029082P08LogK) = N3.frac (35165982668364296382192172061192431576569041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26702731604872760189284668915924876025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1447994438103 : Int) * 26702731604872760189284668915924876025000000 ≤ (35165982668364296382192172061192431576569041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22879687451100833819728513945117070582282816 rfl
  have hInt18 : (35165982668364296382192172061192431576569041 : Int) * 1099511627776 < ((1447994438103 : Int)+1) * 26702731604872760189284668915924876025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3823044153771926369556154970807805442717183 rfl
  have hBridge19 : (rdn (q11EdgeS003G029082P08LogArgument / pow2z q11EdgeS003G029082P08LogK)) = N3.frac (1447994438103) 1099511627776 := root129_rdn_cert (1447994438103 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082P08LogDown = N3.frac (1447994438103) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1447994438103 : Int) * 1099511627776 = (1447994438103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G029082P08LogArgument / pow2z q11EdgeS003G029082P08LogK)) = q11EdgeS003G029082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082P08LogUp_exact : rup (q11EdgeS003G029082P08LogArgument / pow2z q11EdgeS003G029082P08LogK) = q11EdgeS003G029082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G029082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G029082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P08LogArgument = N3.frac (35165982668364296382192172061192431576569041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35165982668364296382192172061192431576569041 : Int) * 1 * (26702731604872760189284668915924876025000000 : Int) = (35165982668364296382192172061192431576569041 : Int) * 26702731604872760189284668915924876025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P08LogArgument / pow2z q11EdgeS003G029082P08LogK) = N3.frac (35165982668364296382192172061192431576569041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26702731604872760189284668915924876025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1447994438104 : Int)-1) * 26702731604872760189284668915924876025000000 < (35165982668364296382192172061192431576569041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22879687451100833819728513945117070582282815 rfl
  have hInt18 : (35165982668364296382192172061192431576569041 : Int) * 1099511627776 ≤ (1447994438104 : Int) * 26702731604872760189284668915924876025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3823044153771926369556154970807805442717184 rfl
  have hBridge19 : (rup (q11EdgeS003G029082P08LogArgument / pow2z q11EdgeS003G029082P08LogK)) = N3.frac (1447994438104) 1099511627776 := root129_rup_cert (1447994438104 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082P08LogUp = N3.frac (180999304763) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1447994438104 : Int) * 137438953472 = (180999304763 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G029082P08LogArgument / pow2z q11EdgeS003G029082P08LogK)) = q11EdgeS003G029082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082P08LogY_exact : logCoordinate q11EdgeS003G029082P08LogDown = q11EdgeS003G029082P08LogY := by
  have hBridge1 : q11EdgeS003G029082P08LogDown = N3.frac (1447994438103) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1447994438103 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (348482810327 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G029082P08LogDown - (1 : Rat)) = N3.frac (348482810327) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1447994438103 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2547506065879 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G029082P08LogDown + (1 : Rat)) = N3.frac (2547506065879) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (348482810327 : Int) * 1099511627776 * (2547506065879 : Int) = (348482810327 : Int) * 1099511627776 * (2547506065879 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G029082P08LogDown - (1 : Rat)) / (q11EdgeS003G029082P08LogDown + (1 : Rat))) = N3.frac (348482810327) (2547506065879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G029082P08LogDown = ((q11EdgeS003G029082P08LogDown - (1 : Rat)) / (q11EdgeS003G029082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G029082P08LogDown = N3.frac (348482810327) (2547506065879) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G029082P08LogY = N3.frac (348482810327) (2547506065879) := rfl
  have hInt23 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (348482810327 : Int) * 2547506065879 = (348482810327 : Int) * 2547506065879 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G029082P08LogDown = q11EdgeS003G029082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G029082P08LogH0 : Rat := ((40140857213955955240995056545366995890331910244849648351965367071486492577835006245806962389710423088377132351371485051016644908 : Rat) / 39889216566756998948642102417724844874650078115305777574132749953743080086813055240221589528069913982869334636915178468932981465)
def q11EdgeS003G029082P08LogH1 : Rat := ((2072135125173437137903786886266552026748223987840267778117062747587363165618218498062480131354569544867 : Rat) / 6146459908439647180075758974194471502331270078241677502425556982612674760825338613150225021728603217865)
def q11EdgeS003G029082P08LogH2 : Rat := ((191988669554266732939572177288169271271560068889288223263740984422762245708128 : Rat) / 947097302420832015445223230744505508831705283421978709720606249614939669198265)
def q11EdgeS003G029082P08LogH3 : Rat := ((4231230858232475460883742752721236888342484682549455 : Rat) / 29187314767030815353927882697803984140441812338632533)
def q11EdgeS003G029082P08LogH4 : Rat := ((72480621134433933489091412 : Rat) / 642488928413339688916221459)
def q11EdgeS003G029082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082P08LogP1 : Rat := ((121440269093403857846929 : Rat) / 6489787155690299888042641)
def q11EdgeS003G029082P08LogP2 : Rat := ((14747738957478340253861917828491320127594731041 : Rat) / 42117337326162792718510653243584392699050234254881)
def q11EdgeS003G029082P08LogP3 : Rat := ((1790969387515444915250443371135117283921392456107095305450703102823089 : Rat) / 273332554811206930864422288815153105001935146730729786355153318792190380721)
def q11EdgeS003G029082P08LogP4 : Rat := ((217495804357924322242390159914413256758208451061932233067937449099985500686543629425128943681 : Rat) / 1773870103445785621955485995438519914092718637299185426385442130624148560122752846508001449272324161)
def q11EdgeS003G029082P08LogP5 : Rat := ((26412749007912649167309588523561981025161146074336476915693960784475552100148563274624917378345935776536208759805649 : Rat) / 11512039413205483102061212818968209199033211577288824696719408356058608971663219405547356285157262332718422694636415142549201)
def q11EdgeS003G029082P08LogP6 : Rat := ((3207571347017447897062390492417685741672432252598405870696304862651159897574089265627391788014345272817926412158871441888649935721631501921 : Rat) / 74710685519621441129404628555218467196271486174153123310355141195013041260974054470353579238151576202853454905529431132136920441058363862882928479841)
theorem q11EdgeS003G029082P08LogH6_exact : hsum (q11EdgeS003G029082P08LogY ^ 2) 6 0 = q11EdgeS003G029082P08LogH6 := by
  have hBridge1 : q11EdgeS003G029082P08LogY = N3.frac (348482810327) (2547506065879) := rfl
  have hInt2 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (348482810327 : Int) * (348482810327 : Int) * (6489787155690299888042641 : Int) = (121440269093403857846929 : Int) * 2547506065879 * 2547506065879 := rfl
  have hBridge6 : (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) = N3.frac (121440269093403857846929) (6489787155690299888042641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P08LogY ^ 2) = (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) := pow_two q11EdgeS003G029082P08LogY
  have hBridge8 : (q11EdgeS003G029082P08LogY ^ 2) = N3.frac (121440269093403857846929) (6489787155690299888042641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G029082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G029082P08LogH5_exact : hsum (q11EdgeS003G029082P08LogY ^ 2) 5 1 = q11EdgeS003G029082P08LogH5 := by
  have hBridge1 : q11EdgeS003G029082P08LogY = N3.frac (348482810327) (2547506065879) := rfl
  have hInt2 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (348482810327 : Int) * (348482810327 : Int) * (6489787155690299888042641 : Int) = (121440269093403857846929 : Int) * 2547506065879 * 2547506065879 := rfl
  have hBridge6 : (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) = N3.frac (121440269093403857846929) (6489787155690299888042641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P08LogY ^ 2) = (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) := pow_two q11EdgeS003G029082P08LogY
  have hBridge8 : (q11EdgeS003G029082P08LogY ^ 2) = N3.frac (121440269093403857846929) (6489787155690299888042641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121440269093403857846929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6489787155690299888042641 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G029082P08LogY ^ 2) * q11EdgeS003G029082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082P08LogY ^ 2) * q11EdgeS003G029082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082P08LogY ^ 2) * q11EdgeS003G029082P08LogH6)) = q11EdgeS003G029082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P08LogY ^ 2) 5 0 q11EdgeS003G029082P08LogH6 q11EdgeS003G029082P08LogH5 q11EdgeS003G029082P08LogH6_exact hBridge32
theorem q11EdgeS003G029082P08LogH4_exact : hsum (q11EdgeS003G029082P08LogY ^ 2) 4 2 = q11EdgeS003G029082P08LogH4 := by
  have hBridge1 : q11EdgeS003G029082P08LogY = N3.frac (348482810327) (2547506065879) := rfl
  have hInt2 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (348482810327 : Int) * (348482810327 : Int) * (6489787155690299888042641 : Int) = (121440269093403857846929 : Int) * 2547506065879 * 2547506065879 := rfl
  have hBridge6 : (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) = N3.frac (121440269093403857846929) (6489787155690299888042641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P08LogY ^ 2) = (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) := pow_two q11EdgeS003G029082P08LogY
  have hBridge8 : (q11EdgeS003G029082P08LogY ^ 2) = N3.frac (121440269093403857846929) (6489787155690299888042641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P08LogH4 = N3.frac (72480621134433933489091412) (642488928413339688916221459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71387658712593298768469051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121440269093403857846929 : Int) * (1 : Int) * (71387658712593298768469051 : Int) = (121440269093403857846929 : Int) * 6489787155690299888042641 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G029082P08LogY ^ 2) * q11EdgeS003G029082P08LogH5) = N3.frac (121440269093403857846929) (71387658712593298768469051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71387658712593298768469051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (642488928413339688916221459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71387658712593298768469051 + (121440269093403857846929 : Int) * 9) * (642488928413339688916221459 : Int) = (72480621134433933489091412 : Int) * 9 * 71387658712593298768469051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082P08LogY ^ 2) * q11EdgeS003G029082P08LogH5)) = N3.frac (72480621134433933489091412) (642488928413339688916221459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (642488928413339688916221459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (642488928413339688916221459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72480621134433933489091412 : Int) * 642488928413339688916221459 = (72480621134433933489091412 : Int) * 642488928413339688916221459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082P08LogY ^ 2) * q11EdgeS003G029082P08LogH5)) = q11EdgeS003G029082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P08LogY ^ 2) 4 1 q11EdgeS003G029082P08LogH5 q11EdgeS003G029082P08LogH4 q11EdgeS003G029082P08LogH5_exact hBridge32
theorem q11EdgeS003G029082P08LogH3_exact : hsum (q11EdgeS003G029082P08LogY ^ 2) 3 3 = q11EdgeS003G029082P08LogH3 := by
  have hBridge1 : q11EdgeS003G029082P08LogY = N3.frac (348482810327) (2547506065879) := rfl
  have hInt2 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (348482810327 : Int) * (348482810327 : Int) * (6489787155690299888042641 : Int) = (121440269093403857846929 : Int) * 2547506065879 * 2547506065879 := rfl
  have hBridge6 : (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) = N3.frac (121440269093403857846929) (6489787155690299888042641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P08LogY ^ 2) = (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) := pow_two q11EdgeS003G029082P08LogY
  have hBridge8 : (q11EdgeS003G029082P08LogY ^ 2) = N3.frac (121440269093403857846929) (6489787155690299888042641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P08LogH3 = N3.frac (4231230858232475460883742752721236888342484682549455) (29187314767030815353927882697803984140441812338632533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P08LogH4 = N3.frac (72480621134433933489091412) (642488928413339688916221459) := rfl
  have hInt19 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (642488928413339688916221459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4169616395290116479132554671114854877205973191233219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121440269093403857846929 : Int) * (72480621134433933489091412 : Int) * (4169616395290116479132554671114854877205973191233219 : Int) = (8802066134622711678741154515197430162358784473748 : Int) * 6489787155690299888042641 * 642488928413339688916221459 := rfl
  have hBridge23 : ((q11EdgeS003G029082P08LogY ^ 2) * q11EdgeS003G029082P08LogH4) = N3.frac (8802066134622711678741154515197430162358784473748) (4169616395290116479132554671114854877205973191233219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4169616395290116479132554671114854877205973191233219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29187314767030815353927882697803984140441812338632533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4169616395290116479132554671114854877205973191233219 + (8802066134622711678741154515197430162358784473748 : Int) * 7) * (29187314767030815353927882697803984140441812338632533 : Int) = (4231230858232475460883742752721236888342484682549455 : Int) * 7 * 4169616395290116479132554671114854877205973191233219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082P08LogY ^ 2) * q11EdgeS003G029082P08LogH4)) = N3.frac (4231230858232475460883742752721236888342484682549455) (29187314767030815353927882697803984140441812338632533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29187314767030815353927882697803984140441812338632533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29187314767030815353927882697803984140441812338632533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4231230858232475460883742752721236888342484682549455 : Int) * 29187314767030815353927882697803984140441812338632533 = (4231230858232475460883742752721236888342484682549455 : Int) * 29187314767030815353927882697803984140441812338632533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082P08LogY ^ 2) * q11EdgeS003G029082P08LogH4)) = q11EdgeS003G029082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P08LogY ^ 2) 3 2 q11EdgeS003G029082P08LogH4 q11EdgeS003G029082P08LogH3 q11EdgeS003G029082P08LogH4_exact hBridge32
theorem q11EdgeS003G029082P08LogH2_exact : hsum (q11EdgeS003G029082P08LogY ^ 2) 2 4 = q11EdgeS003G029082P08LogH2 := by
  have hBridge1 : q11EdgeS003G029082P08LogY = N3.frac (348482810327) (2547506065879) := rfl
  have hInt2 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (348482810327 : Int) * (348482810327 : Int) * (6489787155690299888042641 : Int) = (121440269093403857846929 : Int) * 2547506065879 * 2547506065879 := rfl
  have hBridge6 : (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) = N3.frac (121440269093403857846929) (6489787155690299888042641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P08LogY ^ 2) = (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) := pow_two q11EdgeS003G029082P08LogY
  have hBridge8 : (q11EdgeS003G029082P08LogY ^ 2) = N3.frac (121440269093403857846929) (6489787155690299888042641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P08LogH2 = N3.frac (191988669554266732939572177288169271271560068889288223263740984422762245708128) (947097302420832015445223230744505508831705283421978709720606249614939669198265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P08LogH3 = N3.frac (4231230858232475460883742752721236888342484682549455) (29187314767030815353927882697803984140441812338632533) := rfl
  have hInt19 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29187314767030815353927882697803984140441812338632533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (189419460484166403089044646148901101766341056684395741944121249922987933839653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121440269093403857846929 : Int) * (4231230858232475460883742752721236888342484682549455 : Int) * (189419460484166403089044646148901101766341056684395741944121249922987933839653 : Int) = (513841814020065970105506227853633901043802440978496263923946899954862373695 : Int) * 6489787155690299888042641 * 29187314767030815353927882697803984140441812338632533 := rfl
  have hBridge23 : ((q11EdgeS003G029082P08LogY ^ 2) * q11EdgeS003G029082P08LogH3) = N3.frac (513841814020065970105506227853633901043802440978496263923946899954862373695) (189419460484166403089044646148901101766341056684395741944121249922987933839653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189419460484166403089044646148901101766341056684395741944121249922987933839653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (947097302420832015445223230744505508831705283421978709720606249614939669198265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 189419460484166403089044646148901101766341056684395741944121249922987933839653 + (513841814020065970105506227853633901043802440978496263923946899954862373695 : Int) * 5) * (947097302420832015445223230744505508831705283421978709720606249614939669198265 : Int) = (191988669554266732939572177288169271271560068889288223263740984422762245708128 : Int) * 5 * 189419460484166403089044646148901101766341056684395741944121249922987933839653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082P08LogY ^ 2) * q11EdgeS003G029082P08LogH3)) = N3.frac (191988669554266732939572177288169271271560068889288223263740984422762245708128) (947097302420832015445223230744505508831705283421978709720606249614939669198265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (947097302420832015445223230744505508831705283421978709720606249614939669198265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (947097302420832015445223230744505508831705283421978709720606249614939669198265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (191988669554266732939572177288169271271560068889288223263740984422762245708128 : Int) * 947097302420832015445223230744505508831705283421978709720606249614939669198265 = (191988669554266732939572177288169271271560068889288223263740984422762245708128 : Int) * 947097302420832015445223230744505508831705283421978709720606249614939669198265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082P08LogY ^ 2) * q11EdgeS003G029082P08LogH3)) = q11EdgeS003G029082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P08LogY ^ 2) 2 3 q11EdgeS003G029082P08LogH3 q11EdgeS003G029082P08LogH2 q11EdgeS003G029082P08LogH3_exact hBridge32
theorem q11EdgeS003G029082P08LogH1_exact : hsum (q11EdgeS003G029082P08LogY ^ 2) 1 5 = q11EdgeS003G029082P08LogH1 := by
  have hBridge1 : q11EdgeS003G029082P08LogY = N3.frac (348482810327) (2547506065879) := rfl
  have hInt2 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (348482810327 : Int) * (348482810327 : Int) * (6489787155690299888042641 : Int) = (121440269093403857846929 : Int) * 2547506065879 * 2547506065879 := rfl
  have hBridge6 : (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) = N3.frac (121440269093403857846929) (6489787155690299888042641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P08LogY ^ 2) = (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) := pow_two q11EdgeS003G029082P08LogY
  have hBridge8 : (q11EdgeS003G029082P08LogY ^ 2) = N3.frac (121440269093403857846929) (6489787155690299888042641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P08LogH1 = N3.frac (2072135125173437137903786886266552026748223987840267778117062747587363165618218498062480131354569544867) (6146459908439647180075758974194471502331270078241677502425556982612674760825338613150225021728603217865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P08LogH2 = N3.frac (191988669554266732939572177288169271271560068889288223263740984422762245708128) (947097302420832015445223230744505508831705283421978709720606249614939669198265) := rfl
  have hInt19 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (947097302420832015445223230744505508831705283421978709720606249614939669198265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6146459908439647180075758974194471502331270078241677502425556982612674760825338613150225021728603217865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121440269093403857846929 : Int) * (191988669554266732939572177288169271271560068889288223263740984422762245708128 : Int) * (6146459908439647180075758974194471502331270078241677502425556982612674760825338613150225021728603217865 : Int) = (23315155693554744545200561535061525971133961759708610641877086716471578676438960345738457445035138912 : Int) * 6489787155690299888042641 * 947097302420832015445223230744505508831705283421978709720606249614939669198265 := rfl
  have hBridge23 : ((q11EdgeS003G029082P08LogY ^ 2) * q11EdgeS003G029082P08LogH2) = N3.frac (23315155693554744545200561535061525971133961759708610641877086716471578676438960345738457445035138912) (6146459908439647180075758974194471502331270078241677502425556982612674760825338613150225021728603217865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6146459908439647180075758974194471502331270078241677502425556982612674760825338613150225021728603217865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6146459908439647180075758974194471502331270078241677502425556982612674760825338613150225021728603217865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6146459908439647180075758974194471502331270078241677502425556982612674760825338613150225021728603217865 + (23315155693554744545200561535061525971133961759708610641877086716471578676438960345738457445035138912 : Int) * 3) * (6146459908439647180075758974194471502331270078241677502425556982612674760825338613150225021728603217865 : Int) = (2072135125173437137903786886266552026748223987840267778117062747587363165618218498062480131354569544867 : Int) * 3 * 6146459908439647180075758974194471502331270078241677502425556982612674760825338613150225021728603217865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082P08LogY ^ 2) * q11EdgeS003G029082P08LogH2)) = N3.frac (2072135125173437137903786886266552026748223987840267778117062747587363165618218498062480131354569544867) (6146459908439647180075758974194471502331270078241677502425556982612674760825338613150225021728603217865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6146459908439647180075758974194471502331270078241677502425556982612674760825338613150225021728603217865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6146459908439647180075758974194471502331270078241677502425556982612674760825338613150225021728603217865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2072135125173437137903786886266552026748223987840267778117062747587363165618218498062480131354569544867 : Int) * 6146459908439647180075758974194471502331270078241677502425556982612674760825338613150225021728603217865 = (2072135125173437137903786886266552026748223987840267778117062747587363165618218498062480131354569544867 : Int) * 6146459908439647180075758974194471502331270078241677502425556982612674760825338613150225021728603217865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082P08LogY ^ 2) * q11EdgeS003G029082P08LogH2)) = q11EdgeS003G029082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P08LogY ^ 2) 1 4 q11EdgeS003G029082P08LogH2 q11EdgeS003G029082P08LogH1 q11EdgeS003G029082P08LogH2_exact hBridge32
theorem q11EdgeS003G029082P08LogH0_exact : hsum (q11EdgeS003G029082P08LogY ^ 2) 0 6 = q11EdgeS003G029082P08LogH0 := by
  have hBridge1 : q11EdgeS003G029082P08LogY = N3.frac (348482810327) (2547506065879) := rfl
  have hInt2 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (348482810327 : Int) * (348482810327 : Int) * (6489787155690299888042641 : Int) = (121440269093403857846929 : Int) * 2547506065879 * 2547506065879 := rfl
  have hBridge6 : (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) = N3.frac (121440269093403857846929) (6489787155690299888042641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P08LogY ^ 2) = (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) := pow_two q11EdgeS003G029082P08LogY
  have hBridge8 : (q11EdgeS003G029082P08LogY ^ 2) = N3.frac (121440269093403857846929) (6489787155690299888042641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P08LogH0 = N3.frac (40140857213955955240995056545366995890331910244849648351965367071486492577835006245806962389710423088377132351371485051016644908) (39889216566756998948642102417724844874650078115305777574132749953743080086813055240221589528069913982869334636915178468932981465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P08LogH1 = N3.frac (2072135125173437137903786886266552026748223987840267778117062747587363165618218498062480131354569544867) (6146459908439647180075758974194471502331270078241677502425556982612674760825338613150225021728603217865) := rfl
  have hInt19 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6146459908439647180075758974194471502331270078241677502425556982612674760825338613150225021728603217865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39889216566756998948642102417724844874650078115305777574132749953743080086813055240221589528069913982869334636915178468932981465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121440269093403857846929 : Int) * (2072135125173437137903786886266552026748223987840267778117062747587363165618218498062480131354569544867 : Int) * (39889216566756998948642102417724844874650078115305777574132749953743080086813055240221589528069913982869334636915178468932981465 : Int) = (251640647198956292352954127642151015681832129543870777832617117743412491021951005585372861640509105507797714456306582083663443 : Int) * 6489787155690299888042641 * 6146459908439647180075758974194471502331270078241677502425556982612674760825338613150225021728603217865 := rfl
  have hBridge23 : ((q11EdgeS003G029082P08LogY ^ 2) * q11EdgeS003G029082P08LogH1) = N3.frac (251640647198956292352954127642151015681832129543870777832617117743412491021951005585372861640509105507797714456306582083663443) (39889216566756998948642102417724844874650078115305777574132749953743080086813055240221589528069913982869334636915178468932981465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39889216566756998948642102417724844874650078115305777574132749953743080086813055240221589528069913982869334636915178468932981465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39889216566756998948642102417724844874650078115305777574132749953743080086813055240221589528069913982869334636915178468932981465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39889216566756998948642102417724844874650078115305777574132749953743080086813055240221589528069913982869334636915178468932981465 + (251640647198956292352954127642151015681832129543870777832617117743412491021951005585372861640509105507797714456306582083663443 : Int) * 1) * (39889216566756998948642102417724844874650078115305777574132749953743080086813055240221589528069913982869334636915178468932981465 : Int) = (40140857213955955240995056545366995890331910244849648351965367071486492577835006245806962389710423088377132351371485051016644908 : Int) * 1 * 39889216566756998948642102417724844874650078115305777574132749953743080086813055240221589528069913982869334636915178468932981465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082P08LogY ^ 2) * q11EdgeS003G029082P08LogH1)) = N3.frac (40140857213955955240995056545366995890331910244849648351965367071486492577835006245806962389710423088377132351371485051016644908) (39889216566756998948642102417724844874650078115305777574132749953743080086813055240221589528069913982869334636915178468932981465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39889216566756998948642102417724844874650078115305777574132749953743080086813055240221589528069913982869334636915178468932981465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39889216566756998948642102417724844874650078115305777574132749953743080086813055240221589528069913982869334636915178468932981465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40140857213955955240995056545366995890331910244849648351965367071486492577835006245806962389710423088377132351371485051016644908 : Int) * 39889216566756998948642102417724844874650078115305777574132749953743080086813055240221589528069913982869334636915178468932981465 = (40140857213955955240995056545366995890331910244849648351965367071486492577835006245806962389710423088377132351371485051016644908 : Int) * 39889216566756998948642102417724844874650078115305777574132749953743080086813055240221589528069913982869334636915178468932981465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082P08LogY ^ 2) * q11EdgeS003G029082P08LogH1)) = q11EdgeS003G029082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P08LogY ^ 2) 0 5 q11EdgeS003G029082P08LogH1 q11EdgeS003G029082P08LogH0 q11EdgeS003G029082P08LogH1_exact hBridge32
theorem q11EdgeS003G029082P08LogP0_exact : (q11EdgeS003G029082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G029082P08LogP0 := by
  have hBridge1 : q11EdgeS003G029082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G029082P08LogP1_exact : (q11EdgeS003G029082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G029082P08LogP1 := by
  have hBridge1 : q11EdgeS003G029082P08LogP1 = N3.frac (121440269093403857846929) (6489787155690299888042641) := rfl
  have hBridge2 : q11EdgeS003G029082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082P08LogY = N3.frac (348482810327) (2547506065879) := rfl
  have hInt4 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (348482810327 : Int) * (348482810327 : Int) * (6489787155690299888042641 : Int) = (121440269093403857846929 : Int) * 2547506065879 * 2547506065879 := rfl
  have hBridge8 : (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) = N3.frac (121440269093403857846929) (6489787155690299888042641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P08LogY ^ 2) = (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) := pow_two q11EdgeS003G029082P08LogY
  have hBridge10 : (q11EdgeS003G029082P08LogY ^ 2) = N3.frac (121440269093403857846929) (6489787155690299888042641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (121440269093403857846929 : Int) * (6489787155690299888042641 : Int) = (121440269093403857846929 : Int) * 1 * 6489787155690299888042641 := rfl
  have hBridge15 : (q11EdgeS003G029082P08LogP0 * (q11EdgeS003G029082P08LogY ^ 2)) = N3.frac (121440269093403857846929) (6489787155690299888042641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121440269093403857846929 : Int) * 6489787155690299888042641 = (121440269093403857846929 : Int) * 6489787155690299888042641 := rfl
  have hBridge19 : (q11EdgeS003G029082P08LogP0 * (q11EdgeS003G029082P08LogY ^ 2)) = q11EdgeS003G029082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P08LogY ^ 2) 0 q11EdgeS003G029082P08LogP0 q11EdgeS003G029082P08LogP1 q11EdgeS003G029082P08LogP0_exact hBridge19
theorem q11EdgeS003G029082P08LogP2_exact : (q11EdgeS003G029082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G029082P08LogP2 := by
  have hBridge1 : q11EdgeS003G029082P08LogP2 = N3.frac (14747738957478340253861917828491320127594731041) (42117337326162792718510653243584392699050234254881) := rfl
  have hBridge2 : q11EdgeS003G029082P08LogP1 = N3.frac (121440269093403857846929) (6489787155690299888042641) := rfl
  have hBridge3 : q11EdgeS003G029082P08LogY = N3.frac (348482810327) (2547506065879) := rfl
  have hInt4 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (348482810327 : Int) * (348482810327 : Int) * (6489787155690299888042641 : Int) = (121440269093403857846929 : Int) * 2547506065879 * 2547506065879 := rfl
  have hBridge8 : (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) = N3.frac (121440269093403857846929) (6489787155690299888042641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P08LogY ^ 2) = (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) := pow_two q11EdgeS003G029082P08LogY
  have hBridge10 : (q11EdgeS003G029082P08LogY ^ 2) = N3.frac (121440269093403857846929) (6489787155690299888042641) := hBridge9.trans hBridge8
  have hInt11 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42117337326162792718510653243584392699050234254881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121440269093403857846929 : Int) * (121440269093403857846929 : Int) * (42117337326162792718510653243584392699050234254881 : Int) = (14747738957478340253861917828491320127594731041 : Int) * 6489787155690299888042641 * 6489787155690299888042641 := rfl
  have hBridge15 : (q11EdgeS003G029082P08LogP1 * (q11EdgeS003G029082P08LogY ^ 2)) = N3.frac (14747738957478340253861917828491320127594731041) (42117337326162792718510653243584392699050234254881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42117337326162792718510653243584392699050234254881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42117337326162792718510653243584392699050234254881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14747738957478340253861917828491320127594731041 : Int) * 42117337326162792718510653243584392699050234254881 = (14747738957478340253861917828491320127594731041 : Int) * 42117337326162792718510653243584392699050234254881 := rfl
  have hBridge19 : (q11EdgeS003G029082P08LogP1 * (q11EdgeS003G029082P08LogY ^ 2)) = q11EdgeS003G029082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P08LogY ^ 2) 1 q11EdgeS003G029082P08LogP1 q11EdgeS003G029082P08LogP2 q11EdgeS003G029082P08LogP1_exact hBridge19
theorem q11EdgeS003G029082P08LogP3_exact : (q11EdgeS003G029082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G029082P08LogP3 := by
  have hBridge1 : q11EdgeS003G029082P08LogP3 = N3.frac (1790969387515444915250443371135117283921392456107095305450703102823089) (273332554811206930864422288815153105001935146730729786355153318792190380721) := rfl
  have hBridge2 : q11EdgeS003G029082P08LogP2 = N3.frac (14747738957478340253861917828491320127594731041) (42117337326162792718510653243584392699050234254881) := rfl
  have hBridge3 : q11EdgeS003G029082P08LogY = N3.frac (348482810327) (2547506065879) := rfl
  have hInt4 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (348482810327 : Int) * (348482810327 : Int) * (6489787155690299888042641 : Int) = (121440269093403857846929 : Int) * 2547506065879 * 2547506065879 := rfl
  have hBridge8 : (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) = N3.frac (121440269093403857846929) (6489787155690299888042641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P08LogY ^ 2) = (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) := pow_two q11EdgeS003G029082P08LogY
  have hBridge10 : (q11EdgeS003G029082P08LogY ^ 2) = N3.frac (121440269093403857846929) (6489787155690299888042641) := hBridge9.trans hBridge8
  have hInt11 : (42117337326162792718510653243584392699050234254881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (273332554811206930864422288815153105001935146730729786355153318792190380721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14747738957478340253861917828491320127594731041 : Int) * (121440269093403857846929 : Int) * (273332554811206930864422288815153105001935146730729786355153318792190380721 : Int) = (1790969387515444915250443371135117283921392456107095305450703102823089 : Int) * 42117337326162792718510653243584392699050234254881 * 6489787155690299888042641 := rfl
  have hBridge15 : (q11EdgeS003G029082P08LogP2 * (q11EdgeS003G029082P08LogY ^ 2)) = N3.frac (1790969387515444915250443371135117283921392456107095305450703102823089) (273332554811206930864422288815153105001935146730729786355153318792190380721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (273332554811206930864422288815153105001935146730729786355153318792190380721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (273332554811206930864422288815153105001935146730729786355153318792190380721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1790969387515444915250443371135117283921392456107095305450703102823089 : Int) * 273332554811206930864422288815153105001935146730729786355153318792190380721 = (1790969387515444915250443371135117283921392456107095305450703102823089 : Int) * 273332554811206930864422288815153105001935146730729786355153318792190380721 := rfl
  have hBridge19 : (q11EdgeS003G029082P08LogP2 * (q11EdgeS003G029082P08LogY ^ 2)) = q11EdgeS003G029082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P08LogY ^ 2) 2 q11EdgeS003G029082P08LogP2 q11EdgeS003G029082P08LogP3 q11EdgeS003G029082P08LogP2_exact hBridge19
theorem q11EdgeS003G029082P08LogP4_exact : (q11EdgeS003G029082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G029082P08LogP4 := by
  have hBridge1 : q11EdgeS003G029082P08LogP4 = N3.frac (217495804357924322242390159914413256758208451061932233067937449099985500686543629425128943681) (1773870103445785621955485995438519914092718637299185426385442130624148560122752846508001449272324161) := rfl
  have hBridge2 : q11EdgeS003G029082P08LogP3 = N3.frac (1790969387515444915250443371135117283921392456107095305450703102823089) (273332554811206930864422288815153105001935146730729786355153318792190380721) := rfl
  have hBridge3 : q11EdgeS003G029082P08LogY = N3.frac (348482810327) (2547506065879) := rfl
  have hInt4 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (348482810327 : Int) * (348482810327 : Int) * (6489787155690299888042641 : Int) = (121440269093403857846929 : Int) * 2547506065879 * 2547506065879 := rfl
  have hBridge8 : (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) = N3.frac (121440269093403857846929) (6489787155690299888042641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P08LogY ^ 2) = (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) := pow_two q11EdgeS003G029082P08LogY
  have hBridge10 : (q11EdgeS003G029082P08LogY ^ 2) = N3.frac (121440269093403857846929) (6489787155690299888042641) := hBridge9.trans hBridge8
  have hInt11 : (273332554811206930864422288815153105001935146730729786355153318792190380721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1773870103445785621955485995438519914092718637299185426385442130624148560122752846508001449272324161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1790969387515444915250443371135117283921392456107095305450703102823089 : Int) * (121440269093403857846929 : Int) * (1773870103445785621955485995438519914092718637299185426385442130624148560122752846508001449272324161 : Int) = (217495804357924322242390159914413256758208451061932233067937449099985500686543629425128943681 : Int) * 273332554811206930864422288815153105001935146730729786355153318792190380721 * 6489787155690299888042641 := rfl
  have hBridge15 : (q11EdgeS003G029082P08LogP3 * (q11EdgeS003G029082P08LogY ^ 2)) = N3.frac (217495804357924322242390159914413256758208451061932233067937449099985500686543629425128943681) (1773870103445785621955485995438519914092718637299185426385442130624148560122752846508001449272324161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1773870103445785621955485995438519914092718637299185426385442130624148560122752846508001449272324161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1773870103445785621955485995438519914092718637299185426385442130624148560122752846508001449272324161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (217495804357924322242390159914413256758208451061932233067937449099985500686543629425128943681 : Int) * 1773870103445785621955485995438519914092718637299185426385442130624148560122752846508001449272324161 = (217495804357924322242390159914413256758208451061932233067937449099985500686543629425128943681 : Int) * 1773870103445785621955485995438519914092718637299185426385442130624148560122752846508001449272324161 := rfl
  have hBridge19 : (q11EdgeS003G029082P08LogP3 * (q11EdgeS003G029082P08LogY ^ 2)) = q11EdgeS003G029082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P08LogY ^ 2) 3 q11EdgeS003G029082P08LogP3 q11EdgeS003G029082P08LogP4 q11EdgeS003G029082P08LogP3_exact hBridge19
theorem q11EdgeS003G029082P08LogP5_exact : (q11EdgeS003G029082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G029082P08LogP5 := by
  have hBridge1 : q11EdgeS003G029082P08LogP5 = N3.frac (26412749007912649167309588523561981025161146074336476915693960784475552100148563274624917378345935776536208759805649) (11512039413205483102061212818968209199033211577288824696719408356058608971663219405547356285157262332718422694636415142549201) := rfl
  have hBridge2 : q11EdgeS003G029082P08LogP4 = N3.frac (217495804357924322242390159914413256758208451061932233067937449099985500686543629425128943681) (1773870103445785621955485995438519914092718637299185426385442130624148560122752846508001449272324161) := rfl
  have hBridge3 : q11EdgeS003G029082P08LogY = N3.frac (348482810327) (2547506065879) := rfl
  have hInt4 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (348482810327 : Int) * (348482810327 : Int) * (6489787155690299888042641 : Int) = (121440269093403857846929 : Int) * 2547506065879 * 2547506065879 := rfl
  have hBridge8 : (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) = N3.frac (121440269093403857846929) (6489787155690299888042641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P08LogY ^ 2) = (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) := pow_two q11EdgeS003G029082P08LogY
  have hBridge10 : (q11EdgeS003G029082P08LogY ^ 2) = N3.frac (121440269093403857846929) (6489787155690299888042641) := hBridge9.trans hBridge8
  have hInt11 : (1773870103445785621955485995438519914092718637299185426385442130624148560122752846508001449272324161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11512039413205483102061212818968209199033211577288824696719408356058608971663219405547356285157262332718422694636415142549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (217495804357924322242390159914413256758208451061932233067937449099985500686543629425128943681 : Int) * (121440269093403857846929 : Int) * (11512039413205483102061212818968209199033211577288824696719408356058608971663219405547356285157262332718422694636415142549201 : Int) = (26412749007912649167309588523561981025161146074336476915693960784475552100148563274624917378345935776536208759805649 : Int) * 1773870103445785621955485995438519914092718637299185426385442130624148560122752846508001449272324161 * 6489787155690299888042641 := rfl
  have hBridge15 : (q11EdgeS003G029082P08LogP4 * (q11EdgeS003G029082P08LogY ^ 2)) = N3.frac (26412749007912649167309588523561981025161146074336476915693960784475552100148563274624917378345935776536208759805649) (11512039413205483102061212818968209199033211577288824696719408356058608971663219405547356285157262332718422694636415142549201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11512039413205483102061212818968209199033211577288824696719408356058608971663219405547356285157262332718422694636415142549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11512039413205483102061212818968209199033211577288824696719408356058608971663219405547356285157262332718422694636415142549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26412749007912649167309588523561981025161146074336476915693960784475552100148563274624917378345935776536208759805649 : Int) * 11512039413205483102061212818968209199033211577288824696719408356058608971663219405547356285157262332718422694636415142549201 = (26412749007912649167309588523561981025161146074336476915693960784475552100148563274624917378345935776536208759805649 : Int) * 11512039413205483102061212818968209199033211577288824696719408356058608971663219405547356285157262332718422694636415142549201 := rfl
  have hBridge19 : (q11EdgeS003G029082P08LogP4 * (q11EdgeS003G029082P08LogY ^ 2)) = q11EdgeS003G029082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P08LogY ^ 2) 4 q11EdgeS003G029082P08LogP4 q11EdgeS003G029082P08LogP5 q11EdgeS003G029082P08LogP4_exact hBridge19
theorem q11EdgeS003G029082P08LogP6_exact : (q11EdgeS003G029082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G029082P08LogP6 := by
  have hBridge1 : q11EdgeS003G029082P08LogP6 = N3.frac (3207571347017447897062390492417685741672432252598405870696304862651159897574089265627391788014345272817926412158871441888649935721631501921) (74710685519621441129404628555218467196271486174153123310355141195013041260974054470353579238151576202853454905529431132136920441058363862882928479841) := rfl
  have hBridge2 : q11EdgeS003G029082P08LogP5 = N3.frac (26412749007912649167309588523561981025161146074336476915693960784475552100148563274624917378345935776536208759805649) (11512039413205483102061212818968209199033211577288824696719408356058608971663219405547356285157262332718422694636415142549201) := rfl
  have hBridge3 : q11EdgeS003G029082P08LogY = N3.frac (348482810327) (2547506065879) := rfl
  have hInt4 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (348482810327 : Int) * (348482810327 : Int) * (6489787155690299888042641 : Int) = (121440269093403857846929 : Int) * 2547506065879 * 2547506065879 := rfl
  have hBridge8 : (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) = N3.frac (121440269093403857846929) (6489787155690299888042641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P08LogY ^ 2) = (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) := pow_two q11EdgeS003G029082P08LogY
  have hBridge10 : (q11EdgeS003G029082P08LogY ^ 2) = N3.frac (121440269093403857846929) (6489787155690299888042641) := hBridge9.trans hBridge8
  have hInt11 : (11512039413205483102061212818968209199033211577288824696719408356058608971663219405547356285157262332718422694636415142549201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74710685519621441129404628555218467196271486174153123310355141195013041260974054470353579238151576202853454905529431132136920441058363862882928479841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26412749007912649167309588523561981025161146074336476915693960784475552100148563274624917378345935776536208759805649 : Int) * (121440269093403857846929 : Int) * (74710685519621441129404628555218467196271486174153123310355141195013041260974054470353579238151576202853454905529431132136920441058363862882928479841 : Int) = (3207571347017447897062390492417685741672432252598405870696304862651159897574089265627391788014345272817926412158871441888649935721631501921 : Int) * 11512039413205483102061212818968209199033211577288824696719408356058608971663219405547356285157262332718422694636415142549201 * 6489787155690299888042641 := rfl
  have hBridge15 : (q11EdgeS003G029082P08LogP5 * (q11EdgeS003G029082P08LogY ^ 2)) = N3.frac (3207571347017447897062390492417685741672432252598405870696304862651159897574089265627391788014345272817926412158871441888649935721631501921) (74710685519621441129404628555218467196271486174153123310355141195013041260974054470353579238151576202853454905529431132136920441058363862882928479841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74710685519621441129404628555218467196271486174153123310355141195013041260974054470353579238151576202853454905529431132136920441058363862882928479841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74710685519621441129404628555218467196271486174153123310355141195013041260974054470353579238151576202853454905529431132136920441058363862882928479841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3207571347017447897062390492417685741672432252598405870696304862651159897574089265627391788014345272817926412158871441888649935721631501921 : Int) * 74710685519621441129404628555218467196271486174153123310355141195013041260974054470353579238151576202853454905529431132136920441058363862882928479841 = (3207571347017447897062390492417685741672432252598405870696304862651159897574089265627391788014345272817926412158871441888649935721631501921 : Int) * 74710685519621441129404628555218467196271486174153123310355141195013041260974054470353579238151576202853454905529431132136920441058363862882928479841 := rfl
  have hBridge19 : (q11EdgeS003G029082P08LogP5 * (q11EdgeS003G029082P08LogY ^ 2)) = q11EdgeS003G029082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P08LogY ^ 2) 5 q11EdgeS003G029082P08LogP5 q11EdgeS003G029082P08LogP6 q11EdgeS003G029082P08LogP5_exact hBridge19
def q11EdgeS003G029082P08LogPositive : QI := ⟨((9459694551 : Rat) / 34359738368), ((75677556415 : Rat) / 274877906944)⟩
theorem q11EdgeS003G029082P08LogPositive_exact : logPos q11EdgeS003G029082P08LogArgument q11EdgeS003G029082P08LogK = q11EdgeS003G029082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G029082P08LogArgument q11EdgeS003G029082P08LogK q11EdgeS003G029082P08LogDown q11EdgeS003G029082P08LogUp q11EdgeS003G029082P08LogY q11EdgeS003G029082P08LogH0 q11EdgeS003G029082P08LogP6 q11EdgeS003G029082P08LogPositive
    q11EdgeS003G029082P08LogDown_exact q11EdgeS003G029082P08LogUp_exact q11EdgeS003G029082P08LogY_exact q11EdgeS003G029082P08LogH0_exact q11EdgeS003G029082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P08LogDown = N3.frac (1447994438103) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G029082P08LogUp = N3.frac (180999304763) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G029082P08LogY = N3.frac (348482810327) (2547506065879) := rfl
  have hBridge7 : q11EdgeS003G029082P08LogH0 = N3.frac (40140857213955955240995056545366995890331910244849648351965367071486492577835006245806962389710423088377132351371485051016644908) (39889216566756998948642102417724844874650078115305777574132749953743080086813055240221589528069913982869334636915178468932981465) := rfl
  have hBridge8 : q11EdgeS003G029082P08LogP6 = N3.frac (3207571347017447897062390492417685741672432252598405870696304862651159897574089265627391788014345272817926412158871441888649935721631501921) (74710685519621441129404628555218467196271486174153123310355141195013041260974054470353579238151576202853454905529431132136920441058363862882928479841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1447994438103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1447994438102 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G029082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2547506065879 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2547506065878 rfl
  have hInt15 : (0 : Int) * 2547506065879 ≤ (348482810327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 348482810327 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G029082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39889216566756998948642102417724844874650078115305777574132749953743080086813055240221589528069913982869334636915178468932981465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101618021166974553565043781499361613844535377396282656362997946109951653182277152141953206822853370810561390480998135186012626234812175932735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (348482810327 : Int) * (40140857213955955240995056545366995890331910244849648351965367071486492577835006245806962389710423088377132351371485051016644908 : Int) * (101618021166974553565043781499361613844535377396282656362997946109951653182277152141953206822853370810561390480998135186012626234812175932735 : Int) = (13988398730854202807579781864843766699456323570931528135270595150845758842944169765858408013509480025561849771447164743349749385994474364916 : Int) * 2547506065879 * 39889216566756998948642102417724844874650078115305777574132749953743080086813055240221589528069913982869334636915178468932981465 := rfl
  have hBridge21 : (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogH0) = N3.frac (13988398730854202807579781864843766699456323570931528135270595150845758842944169765858408013509480025561849771447164743349749385994474364916) (101618021166974553565043781499361613844535377396282656362997946109951653182277152141953206822853370810561390480998135186012626234812175932735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (101618021166974553565043781499361613844535377396282656362997946109951653182277152141953206822853370810561390480998135186012626234812175932735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (101618021166974553565043781499361613844535377396282656362997946109951653182277152141953206822853370810561390480998135186012626234812175932735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (13988398730854202807579781864843766699456323570931528135270595150845758842944169765858408013509480025561849771447164743349749385994474364916 : Int) * (101618021166974553565043781499361613844535377396282656362997946109951653182277152141953206822853370810561390480998135186012626234812175932735 : Int) = (27976797461708405615159563729687533398912647141863056270541190301691517685888339531716816027018960051123699542894329486699498771988948729832 : Int) * 1 * 101618021166974553565043781499361613844535377396282656362997946109951653182277152141953206822853370810561390480998135186012626234812175932735 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogH0)) = N3.frac (27976797461708405615159563729687533398912647141863056270541190301691517685888339531716816027018960051123699542894329486699498771988948729832) (101618021166974553565043781499361613844535377396282656362997946109951653182277152141953206822853370810561390480998135186012626234812175932735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (74710685519621441129404628555218467196271486174153123310355141195013041260974054470353579238151576202853454905529431132136920441058363862882928479841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (190325924547213990352945987836237901082542189080741364218903194888029239476843114839262299683090015916414082160348414707078991199167010027361390522830271869445239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (348482810327 : Int) * (3207571347017447897062390492417685741672432252598405870696304862651159897574089265627391788014345272817926412158871441888649935721631501921 : Int) * (190325924547213990352945987836237901082542189080741364218903194888029239476843114839262299683090015916414082160348414707078991199167010027361390522830271869445239 : Int) = (1117783477333001192671598046454400511975526528447007625940423694871031940952860096983397093118320475662498518693803623274059398204182052554923979138167 : Int) * 2547506065879 * 74710685519621441129404628555218467196271486174153123310355141195013041260974054470353579238151576202853454905529431132136920441058363862882928479841 := rfl
  have hBridge31 : (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogP6) = N3.frac (1117783477333001192671598046454400511975526528447007625940423694871031940952860096983397093118320475662498518693803623274059398204182052554923979138167) (190325924547213990352945987836237901082542189080741364218903194888029239476843114839262299683090015916414082160348414707078991199167010027361390522830271869445239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2547506065879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (348482810327 : Int) * (348482810327 : Int) * (6489787155690299888042641 : Int) = (121440269093403857846929 : Int) * 2547506065879 * 2547506065879 := rfl
  have hBridge36 : (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) = N3.frac (121440269093403857846929) (6489787155690299888042641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G029082P08LogY ^ 2) = (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogY) := pow_two q11EdgeS003G029082P08LogY
  have hBridge38 : (q11EdgeS003G029082P08LogY ^ 2) = N3.frac (121440269093403857846929) (6489787155690299888042641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6489787155690299888042641 - (121440269093403857846929 : Int) * 1) * (6489787155690299888042641 : Int) = (6368346886596896030195712 : Int) * 1 * 6489787155690299888042641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G029082P08LogY ^ 2)) = N3.frac (6368346886596896030195712) (6489787155690299888042641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (190325924547213990352945987836237901082542189080741364218903194888029239476843114839262299683090015916414082160348414707078991199167010027361390522830271869445239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6489787155690299888042641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (186764446961281349976362975081602265020276941460736134705985748298878905722137325119095206651913393718435198644776557385603090107618868848217957122305520669032448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6368346886596896030195712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1117783477333001192671598046454400511975526528447007625940423694871031940952860096983397093118320475662498518693803623274059398204182052554923979138167 : Int) * 6489787155690299888042641 * (186764446961281349976362975081602265020276941460736134705985748298878905722137325119095206651913393718435198644776557385603090107618868848217957122305520669032448 : Int) = (1117783477333001192671598046454400511975526528447007625940423694871031940952860096983397093118320475662498518693803623274059398204182052554923979138167 : Int) * 190325924547213990352945987836237901082542189080741364218903194888029239476843114839262299683090015916414082160348414707078991199167010027361390522830271869445239 * (6368346886596896030195712 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogP6) / ((1 : Rat) - (q11EdgeS003G029082P08LogY ^ 2))) = N3.frac (1117783477333001192671598046454400511975526528447007625940423694871031940952860096983397093118320475662498518693803623274059398204182052554923979138167) (186764446961281349976362975081602265020276941460736134705985748298878905722137325119095206651913393718435198644776557385603090107618868848217957122305520669032448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (186764446961281349976362975081602265020276941460736134705985748298878905722137325119095206651913393718435198644776557385603090107618868848217957122305520669032448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (93382223480640674988181487540801132510138470730368067352992874149439452861068662559547603325956696859217599322388278692801545053809434424108978561152760334516224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1117783477333001192671598046454400511975526528447007625940423694871031940952860096983397093118320475662498518693803623274059398204182052554923979138167 : Int) * (93382223480640674988181487540801132510138470730368067352992874149439452861068662559547603325956696859217599322388278692801545053809434424108978561152760334516224 : Int) = (1117783477333001192671598046454400511975526528447007625940423694871031940952860096983397093118320475662498518693803623274059398204182052554923979138167 : Int) * 1 * 186764446961281349976362975081602265020276941460736134705985748298878905722137325119095206651913393718435198644776557385603090107618868848217957122305520669032448 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogP6) / ((1 : Rat) - (q11EdgeS003G029082P08LogY ^ 2)))) = N3.frac (1117783477333001192671598046454400511975526528447007625940423694871031940952860096983397093118320475662498518693803623274059398204182052554923979138167) (93382223480640674988181487540801132510138470730368067352992874149439452861068662559547603325956696859217599322388278692801545053809434424108978561152760334516224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G029082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G029082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G029082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G029082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((180999304763 : Int) * 1099511627776 - (1447994438103 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G029082P08LogUp - q11EdgeS003G029082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1447994438103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1447994438103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1447994438103 : Int) = (1 : Int) * 1099511627776 * (1447994438103 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G029082P08LogUp - q11EdgeS003G029082P08LogDown) / q11EdgeS003G029082P08LogDown) = N3.frac (1) (1447994438103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (101618021166974553565043781499361613844535377396282656362997946109951653182277152141953206822853370810561390480998135186012626234812175932735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (93382223480640674988181487540801132510138470730368067352992874149439452861068662559547603325956696859217599322388278692801545053809434424108978561152760334516224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((27976797461708405615159563729687533398912647141863056270541190301691517685888339531716816027018960051123699542894329486699498771988948729832 : Int) * 93382223480640674988181487540801132510138470730368067352992874149439452861068662559547603325956696859217599322388278692801545053809434424108978561152760334516224 - (1117783477333001192671598046454400511975526528447007625940423694871031940952860096983397093118320475662498518693803623274059398204182052554923979138167 : Int) * 101618021166974553565043781499361613844535377396282656362997946109951653182277152141953206822853370810561390480998135186012626234812175932735) * (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 : Int) = (29694325167412738163981973853334050249765657837812994621523816172287397648909834746237058384420091587736900562662313314120772296354869612162550313886690220890897179 : Int) * 101618021166974553565043781499361613844535377396282656362997946109951653182277152141953206822853370810561390480998135186012626234812175932735 * 93382223480640674988181487540801132510138470730368067352992874149439452861068662559547603325956696859217599322388278692801545053809434424108978561152760334516224 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogP6) / ((1 : Rat) - (q11EdgeS003G029082P08LogY ^ 2))))) = N3.frac (29694325167412738163981973853334050249765657837812994621523816172287397648909834746237058384420091587736900562662313314120772296354869612162550313886690220890897179) (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G029082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((29694325167412738163981973853334050249765657837812994621523816172287397648909834746237058384420091587736900562662313314120772296354869612162550313886690220890897179 : Int) * 1 + (0 : Int) * 107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720) * (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 : Int) = (29694325167412738163981973853334050249765657837812994621523816172287397648909834746237058384420091587736900562662313314120772296354869612162550313886690220890897179 : Int) * 107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogP6) / ((1 : Rat) - (q11EdgeS003G029082P08LogY ^ 2))))) + ((q11EdgeS003G029082P08LogK : Rat) * L2.lo)) = N3.frac (29694325167412738163981973853334050249765657837812994621523816172287397648909834746237058384420091587736900562662313314120772296354869612162550313886690220890897179) (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (101618021166974553565043781499361613844535377396282656362997946109951653182277152141953206822853370810561390480998135186012626234812175932735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (93382223480640674988181487540801132510138470730368067352992874149439452861068662559547603325956696859217599322388278692801545053809434424108978561152760334516224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((27976797461708405615159563729687533398912647141863056270541190301691517685888339531716816027018960051123699542894329486699498771988948729832 : Int) * 93382223480640674988181487540801132510138470730368067352992874149439452861068662559547603325956696859217599322388278692801545053809434424108978561152760334516224 + (1117783477333001192671598046454400511975526528447007625940423694871031940952860096983397093118320475662498518693803623274059398204182052554923979138167 : Int) * 101618021166974553565043781499361613844535377396282656362997946109951653182277152141953206822853370810561390480998135186012626234812175932735) * (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 : Int) = (29694325169994817996621206608405441737075323020476460902236403788209776384061918529838165208451738872840220861442684892303458666117946822014210855288564612700062949 : Int) * 101618021166974553565043781499361613844535377396282656362997946109951653182277152141953206822853370810561390480998135186012626234812175932735 * 93382223480640674988181487540801132510138470730368067352992874149439452861068662559547603325956696859217599322388278692801545053809434424108978561152760334516224 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogP6) / ((1 : Rat) - (q11EdgeS003G029082P08LogY ^ 2))))) = N3.frac (29694325169994817996621206608405441737075323020476460902236403788209776384061918529838165208451738872840220861442684892303458666117946822014210855288564612700062949) (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1447994438103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((29694325169994817996621206608405441737075323020476460902236403788209776384061918529838165208451738872840220861442684892303458666117946822014210855288564612700062949 : Int) * 1447994438103 + (1 : Int) * 107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720) * (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 : Int) = (29694325170069304793864324084727756531801369395105164522372007268282494461170383642680237049775720589809433327453944144956885473595008984159762200326848579989161189 : Int) * 107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 * 1447994438103 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogP6) / ((1 : Rat) - (q11EdgeS003G029082P08LogY ^ 2))))) + ((q11EdgeS003G029082P08LogUp - q11EdgeS003G029082P08LogDown) / q11EdgeS003G029082P08LogDown)) = N3.frac (29694325170069304793864324084727756531801369395105164522372007268282494461170383642680237049775720589809433327453944144956885473595008984159762200326848579989161189) (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G029082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((29694325170069304793864324084727756531801369395105164522372007268282494461170383642680237049775720589809433327453944144956885473595008984159762200326848579989161189 : Int) * 1 + (0 : Int) * 107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720) * (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 : Int) = (29694325170069304793864324084727756531801369395105164522372007268282494461170383642680237049775720589809433327453944144956885473595008984159762200326848579989161189 : Int) * 107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogP6) / ((1 : Rat) - (q11EdgeS003G029082P08LogY ^ 2))))) + ((q11EdgeS003G029082P08LogUp - q11EdgeS003G029082P08LogDown) / q11EdgeS003G029082P08LogDown)) + ((q11EdgeS003G029082P08LogK : Rat) * L2.hi)) = N3.frac (29694325170069304793864324084727756531801369395105164522372007268282494461170383642680237049775720589809433327453944144956885473595008984159762200326848579989161189) (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (302710225632 : Int) * 107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 ≤ (29694325167412738163981973853334050249765657837812994621523816172287397648909834746237058384420091587736900562662313314120772296354869612162550313886690220890897179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13635337541575119399082364252973024079335264425540122617038874753132928878151842392494581896564917179207694416035510179806224234634405800893278525226369064961572864 rfl
  have hInt114 : (29694325167412738163981973853334050249765657837812994621523816172287397648909834746237058384420091587736900562662313314120772296354869612162550313886690220890897179 : Int) * 1099511627776 < ((302710225632 : Int)+1) * 107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94221130578564860212267253856652283969874669268034995175667894889469639176382462863782899944915067693188632801322951710379560302515490958952591712905069121404665855 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogP6) / ((1 : Rat) - (q11EdgeS003G029082P08LogY ^ 2))))) + ((q11EdgeS003G029082P08LogK : Rat) * L2.lo))) = N3.frac (302710225632) 1099511627776 := root129_rdn_cert (302710225632 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((302710225660 : Int)-1) * 107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 < (29694325170069304793864324084727756531801369395105164522372007268282494461170383642680237049775720589809433327453944144956885473595008984159762200326848579989161189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22436597815141096184866926575811868071396665199759057236634464966168382761205431509765394169730303459646615821639133737058877881348026678448961523022939203970269183 rfl
  have hInt118 : (29694325170069304793864324084727756531801369395105164522372007268282494461170383642680237049775720589809433327453944144956885473595008984159762200326848579989161189 : Int) * 1099511627776 ≤ (302710225660 : Int) * 107856468120139979611349618109625308049209933693575117792706769642602568054534305256277481841479984872396327217358461890185784537149896759845870238131438186366238720 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85419870304998883426482691533813439977813268493816060556072304676434185293328873746512087671749681412749711395719328153126906655801870081396908715108498982395969536 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogP6) / ((1 : Rat) - (q11EdgeS003G029082P08LogY ^ 2))))) + ((q11EdgeS003G029082P08LogUp - q11EdgeS003G029082P08LogDown) / q11EdgeS003G029082P08LogDown)) + ((q11EdgeS003G029082P08LogK : Rat) * L2.hi))) = N3.frac (302710225660) 1099511627776 := root129_rup_cert (302710225660 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G029082P08LogPositive.lo = N3.frac (9459694551) (34359738368) := rfl
  have hBridge121 : q11EdgeS003G029082P08LogPositive.hi = N3.frac (75677556415) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (302710225632 : Int) * 34359738368 = (9459694551 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogP6) / ((1 : Rat) - (q11EdgeS003G029082P08LogY ^ 2))))) + ((q11EdgeS003G029082P08LogK : Rat) * L2.lo))) = q11EdgeS003G029082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (302710225660 : Int) * 274877906944 = (75677556415 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P08LogY * q11EdgeS003G029082P08LogP6) / ((1 : Rat) - (q11EdgeS003G029082P08LogY ^ 2))))) + ((q11EdgeS003G029082P08LogUp - q11EdgeS003G029082P08LogDown) / q11EdgeS003G029082P08LogDown)) + ((q11EdgeS003G029082P08LogK : Rat) * L2.hi))) = q11EdgeS003G029082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G029082P08LogValue : QI := ⟨((9459694551 : Rat) / 34359738368), ((75677556415 : Rat) / 274877906944)⟩
theorem q11EdgeS003G029082P08LogValue_exact : logI q11EdgeS003G029082P08LogArgument = q11EdgeS003G029082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G029082P08LogArgument q11EdgeS003G029082P08LogK q11EdgeS003G029082P08LogPositive q11EdgeS003G029082P08LogValue q11EdgeS003G029082P08LogK_exact q11EdgeS003G029082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P08LogArgument = N3.frac (35165982668364296382192172061192431576569041) (26702731604872760189284668915924876025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26702731604872760189284668915924876025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26702731604872760189284668915924876024999999 rfl
  have hInt7 : (0 : Int) * 26702731604872760189284668915924876025000000 < (35165982668364296382192172061192431576569041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35165982668364296382192172061192431576569040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G029082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082P08LogPositive.lo = N3.frac (9459694551) (34359738368) := rfl
  have hBridge10 : q11EdgeS003G029082P08LogPositive.hi = N3.frac (75677556415) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G029082P08LogValue.lo = N3.frac (9459694551) (34359738368) := rfl
  have hBridge12 : q11EdgeS003G029082P08LogValue.hi = N3.frac (75677556415) (274877906944) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9459694551 : Int) * 34359738368 = (9459694551 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS003G029082P08LogPositive.lo = q11EdgeS003G029082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (75677556415 : Int) * 274877906944 = (75677556415 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G029082P08LogPositive.hi = q11EdgeS003G029082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G029082P08AtanMagnitude : Rat := ((5547510483501575626679 : Rat) / 2095497579050000000000)
def q11EdgeS003G029082P08AtanReduced : Rat := ((2095497579050000000000 : Rat) / 5547510483501575626679)
def q11EdgeS003G029082P08AtanRatio : Rat := ((-1356515325401575626679 : Rat) / 13190518546053151253358)
def q11EdgeS003G029082P08AtanDown : Rat := ((-28268493925 : Rat) / 274877906944)
def q11EdgeS003G029082P08AtanUp : Rat := ((-113073975699 : Rat) / 1099511627776)
def q11EdgeS003G029082P08AtanIndex : Nat := 2
theorem q11EdgeS003G029082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G029082P08AtanArgument = q11EdgeS003G029082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G029082P08AtanArgument = N3.frac (5547510483501575626679) (2095497579050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (0 : Int) * 2095497579050000000000 ≤ (5547510483501575626679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5547510483501575626679 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G029082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G029082P08AtanMagnitude = N3.frac (5547510483501575626679) (2095497579050000000000) := rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5547510483501575626679 : Int) * 2095497579050000000000 = (5547510483501575626679 : Int) * 2095497579050000000000 := rfl
  have hBridge11 : q11EdgeS003G029082P08AtanArgument = q11EdgeS003G029082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G029082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G029082P08AtanMagnitude = q11EdgeS003G029082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G029082P08AtanMagnitude = N3.frac (5547510483501575626679) (2095497579050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (1 : Int) * 2095497579050000000000 < (5547510483501575626679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3452012904451575626678 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G029082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5547510483501575626679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5547510483501575626679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2095497579050000000000 * (5547510483501575626679 : Int) = (2095497579050000000000 : Int) * 1 * (5547510483501575626679 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G029082P08AtanMagnitude) = N3.frac (2095497579050000000000) (5547510483501575626679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G029082P08AtanReduced = N3.frac (2095497579050000000000) (5547510483501575626679) := rfl
  have hInt14 : (5547510483501575626679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5547510483501575626679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2095497579050000000000 : Int) * 5547510483501575626679 = (2095497579050000000000 : Int) * 5547510483501575626679 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G029082P08AtanMagnitude) = q11EdgeS003G029082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G029082P08AtanIndex_exact : atIdx q11EdgeS003G029082P08AtanReduced = q11EdgeS003G029082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G029082P08AtanReduced = N3.frac (2095497579050000000000) (5547510483501575626679) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5547510483501575626679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5547510483501575626678 rfl
  have hInt12 : (1 : Int) * 5547510483501575626679 ≤ (2095497579050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11216470148898424373321 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G029082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (5547510483501575626679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5547510483501575626678 rfl
  have hInt24 : (3 : Int) * 5547510483501575626679 ≤ (2095497579050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121449181895273119963 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G029082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (5547510483501575626679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5547510483501575626678 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (2095497579050000000000 : Int) * 8 < (5 : Int) * 5547510483501575626679 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10973571785107878133394 rfl
  have hBridge37 : q11EdgeS003G029082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G029082P08AtanIndex]
theorem q11EdgeS003G029082P08AtanRatio_exact : (q11EdgeS003G029082P08AtanReduced - (q11EdgeS003G029082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G029082P08AtanReduced * ((q11EdgeS003G029082P08AtanIndex : Rat) / 4)) = q11EdgeS003G029082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G029082P08AtanReduced = N3.frac (2095497579050000000000) (5547510483501575626679) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G029082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G029082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G029082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G029082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5547510483501575626679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11095020967003151253358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2095497579050000000000 : Int) * 2 - (1 : Int) * 5547510483501575626679) * (11095020967003151253358 : Int) = (-1356515325401575626679 : Int) * 5547510483501575626679 * 2 := rfl
  have hBridge16 : (q11EdgeS003G029082P08AtanReduced - ((q11EdgeS003G029082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1356515325401575626679) (11095020967003151253358) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5547510483501575626679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5547510483501575626679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2095497579050000000000 : Int) * (1 : Int) * (5547510483501575626679 : Int) = (1047748789525000000000 : Int) * 5547510483501575626679 * 2 := rfl
  have hBridge22 : (q11EdgeS003G029082P08AtanReduced * ((q11EdgeS003G029082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (1047748789525000000000) (5547510483501575626679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5547510483501575626679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5547510483501575626679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5547510483501575626679 + (1047748789525000000000 : Int) * 1) * (5547510483501575626679 : Int) = (6595259273026575626679 : Int) * 1 * 5547510483501575626679 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G029082P08AtanReduced * ((q11EdgeS003G029082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6595259273026575626679) (5547510483501575626679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11095020967003151253358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5547510483501575626679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13190518546053151253358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6595259273026575626679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1356515325401575626679 : Int) * 5547510483501575626679 * (13190518546053151253358 : Int) = (-1356515325401575626679 : Int) * 11095020967003151253358 * (6595259273026575626679 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082P08AtanReduced - ((q11EdgeS003G029082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082P08AtanReduced * ((q11EdgeS003G029082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1356515325401575626679) (13190518546053151253358) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G029082P08AtanRatio = N3.frac (-1356515325401575626679) (13190518546053151253358) := rfl
  have hInt35 : (13190518546053151253358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (13190518546053151253358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1356515325401575626679 : Int) * 13190518546053151253358 = (-1356515325401575626679 : Int) * 13190518546053151253358 := rfl
  have hBridge38 : ((q11EdgeS003G029082P08AtanReduced - ((q11EdgeS003G029082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082P08AtanReduced * ((q11EdgeS003G029082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G029082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G029082P08AtanDown_exact : rdn q11EdgeS003G029082P08AtanRatio = q11EdgeS003G029082P08AtanDown := by
  have hBridge1 : q11EdgeS003G029082P08AtanRatio = N3.frac (-1356515325401575626679) (13190518546053151253358) := rfl
  have hInt2 : 0 < (13190518546053151253358 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-113073975700 : Int) * 13190518546053151253358 ≤ (-1356515325401575626679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11436617565632452364696 rfl
  have hInt4 : (-1356515325401575626679 : Int) * 1099511627776 < ((-113073975700 : Int)+1) * 13190518546053151253358 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1753900980420698888661 rfl
  have hBridge5 : (rdn q11EdgeS003G029082P08AtanRatio) = N3.frac (-113073975700) 1099511627776 := root129_rdn_cert (-113073975700 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082P08AtanDown = N3.frac (-28268493925) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113073975700 : Int) * 274877906944 = (-28268493925 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G029082P08AtanRatio) = q11EdgeS003G029082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G029082P08AtanUp_exact : rup q11EdgeS003G029082P08AtanRatio = q11EdgeS003G029082P08AtanUp := by
  have hBridge1 : q11EdgeS003G029082P08AtanRatio = N3.frac (-1356515325401575626679) (13190518546053151253358) := rfl
  have hInt2 : 0 < (13190518546053151253358 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-113073975699 : Int)-1) * 13190518546053151253358 < (-1356515325401575626679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11436617565632452364695 rfl
  have hInt4 : (-1356515325401575626679 : Int) * 1099511627776 ≤ (-113073975699 : Int) * 13190518546053151253358 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1753900980420698888662 rfl
  have hBridge5 : (rup q11EdgeS003G029082P08AtanRatio) = N3.frac (-113073975699) 1099511627776 := root129_rup_cert (-113073975699 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082P08AtanUp = N3.frac (-113073975699) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113073975699 : Int) * 1099511627776 = (-113073975699 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G029082P08AtanRatio) = q11EdgeS003G029082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G029082P08AtanH0 : Rat := ((242945842140453233425863580024228532756095628405954896929554397757027959965760169878550664838181971257624861117212799 : Rat) / (99 * 2 ^ 380))
def q11EdgeS003G029082P08AtanH1 : Rat := ((1068781026129735038275686451211446131447014746914104194906562053472973901534036570831451698153 : Rat) / (99 * 2 ^ 304))
def q11EdgeS003G029082P08AtanH2 : Rat := ((42384580709858313501359970640589623515798886876946766540628172258655019 : Rat) / (495 * 2 ^ 228))
def q11EdgeS003G029082P08AtanH3 : Rat := ((560581143095130441918269315248556247832955942479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G029082P08AtanH4 : Rat := ((823944531245967700459871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G029082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082P08AtanP1 : Rat := ((799107748787761905625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G029082P08AtanP2 : Rat := ((638573194172644789348933384953931406640625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G029082P08AtanP3 : Rat := ((510288787631512537143046347956295676499552796793255529541015625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G029082P08AtanP4 : Rat := ((407775724315854305153817367535864624753442464787796288462221834825361450347900390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G029082P08AtanP5 : Rat := ((325856741068341356142243827002704517712862190611942571795835838947024635297035222886139893436431884765625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G029082P08AtanP6 : Rat := ((260394646782438902506843217335643592781994758676537056302574558279598566541313848162634415750479239444272112905979156494140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G029082P08AtanH6_exact : hsum (-q11EdgeS003G029082P08AtanDown ^ 2) 6 0 = q11EdgeS003G029082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G029082P08AtanDown = N3.frac (-28268493925) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28268493925 : Int) * (-28268493925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (799107748787761905625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P08AtanDown ^ 2) = (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) := pow_two q11EdgeS003G029082P08AtanDown
  have hBridge8 : (q11EdgeS003G029082P08AtanDown ^ 2) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P08AtanDown ^ 2)) = N3.frac (-799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G029082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G029082P08AtanH5_exact : hsum (-q11EdgeS003G029082P08AtanDown ^ 2) 5 1 = q11EdgeS003G029082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G029082P08AtanDown = N3.frac (-28268493925) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28268493925 : Int) * (-28268493925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (799107748787761905625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P08AtanDown ^ 2) = (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) := pow_two q11EdgeS003G029082P08AtanDown
  have hBridge8 : (q11EdgeS003G029082P08AtanDown ^ 2) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P08AtanDown ^ 2)) = N3.frac (-799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-799107748787761905625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P08AtanDown ^ 2)) * q11EdgeS003G029082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082P08AtanDown ^ 2)) * q11EdgeS003G029082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082P08AtanDown ^ 2)) * q11EdgeS003G029082P08AtanH6)) = q11EdgeS003G029082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P08AtanDown ^ 2) 5 0 q11EdgeS003G029082P08AtanH6 q11EdgeS003G029082P08AtanH5 q11EdgeS003G029082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2c154f7aaf7a4d82 : q11EdgeS003G029082P08AtanH4 = N3.frac (823944531245967700459871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G029082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P08AtanH4_exact : hsum (-q11EdgeS003G029082P08AtanDown ^ 2) 4 2 = q11EdgeS003G029082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G029082P08AtanDown = N3.frac (-28268493925) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28268493925 : Int) * (-28268493925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (799107748787761905625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P08AtanDown ^ 2) = (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) := pow_two q11EdgeS003G029082P08AtanDown
  have hBridge8 : (q11EdgeS003G029082P08AtanDown ^ 2) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P08AtanDown ^ 2)) = N3.frac (-799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P08AtanH4 = N3.frac (823944531245967700459871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2c154f7aaf7a4d82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-799107748787761905625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-799107748787761905625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P08AtanDown ^ 2)) * q11EdgeS003G029082P08AtanH5) = N3.frac (-799107748787761905625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-799107748787761905625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (823944531245967700459871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082P08AtanDown ^ 2)) * q11EdgeS003G029082P08AtanH5)) = N3.frac (823944531245967700459871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (823944531245967700459871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (823944531245967700459871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082P08AtanDown ^ 2)) * q11EdgeS003G029082P08AtanH5)) = q11EdgeS003G029082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P08AtanDown ^ 2) 4 1 q11EdgeS003G029082P08AtanH5 q11EdgeS003G029082P08AtanH4 q11EdgeS003G029082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9a9173266d061244 : q11EdgeS003G029082P08AtanH3 = N3.frac (560581143095130441918269315248556247832955942479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G029082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P08AtanH3_exact : hsum (-q11EdgeS003G029082P08AtanDown ^ 2) 3 3 = q11EdgeS003G029082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G029082P08AtanDown = N3.frac (-28268493925) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28268493925 : Int) * (-28268493925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (799107748787761905625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P08AtanDown ^ 2) = (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) := pow_two q11EdgeS003G029082P08AtanDown
  have hBridge8 : (q11EdgeS003G029082P08AtanDown ^ 2) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P08AtanDown ^ 2)) = N3.frac (-799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P08AtanH3 = N3.frac (560581143095130441918269315248556247832955942479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9a9173266d061244
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P08AtanH4 = N3.frac (823944531245967700459871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2c154f7aaf7a4d82
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-799107748787761905625 : Int) * (823944531245967700459871 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-658420459489952997258846950491975167801674375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P08AtanDown ^ 2)) * q11EdgeS003G029082P08AtanH4) = N3.frac (-658420459489952997258846950491975167801674375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-658420459489952997258846950491975167801674375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560581143095130441918269315248556247832955942479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082P08AtanDown ^ 2)) * q11EdgeS003G029082P08AtanH4)) = N3.frac (560581143095130441918269315248556247832955942479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560581143095130441918269315248556247832955942479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560581143095130441918269315248556247832955942479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082P08AtanDown ^ 2)) * q11EdgeS003G029082P08AtanH4)) = q11EdgeS003G029082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P08AtanDown ^ 2) 3 2 q11EdgeS003G029082P08AtanH4 q11EdgeS003G029082P08AtanH3 q11EdgeS003G029082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_578621a1d63025a3 : q11EdgeS003G029082P08AtanH2 = N3.frac (42384580709858313501359970640589623515798886876946766540628172258655019) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G029082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P08AtanH2_exact : hsum (-q11EdgeS003G029082P08AtanDown ^ 2) 2 4 = q11EdgeS003G029082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G029082P08AtanDown = N3.frac (-28268493925) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28268493925 : Int) * (-28268493925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (799107748787761905625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P08AtanDown ^ 2) = (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) := pow_two q11EdgeS003G029082P08AtanDown
  have hBridge8 : (q11EdgeS003G029082P08AtanDown ^ 2) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P08AtanDown ^ 2)) = N3.frac (-799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P08AtanH2 = N3.frac (42384580709858313501359970640589623515798886876946766540628172258655019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_578621a1d63025a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P08AtanH3 = N3.frac (560581143095130441918269315248556247832955942479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9a9173266d061244
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-799107748787761905625 : Int) * (560581143095130441918269315248556247832955942479 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-63994962181659986678516251449894294248469977671500053887989275220625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P08AtanDown ^ 2)) * q11EdgeS003G029082P08AtanH3) = N3.frac (-63994962181659986678516251449894294248469977671500053887989275220625) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-63994962181659986678516251449894294248469977671500053887989275220625 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42384580709858313501359970640589623515798886876946766540628172258655019 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082P08AtanDown ^ 2)) * q11EdgeS003G029082P08AtanH3)) = N3.frac (42384580709858313501359970640589623515798886876946766540628172258655019) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42384580709858313501359970640589623515798886876946766540628172258655019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42384580709858313501359970640589623515798886876946766540628172258655019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082P08AtanDown ^ 2)) * q11EdgeS003G029082P08AtanH3)) = q11EdgeS003G029082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P08AtanDown ^ 2) 2 3 q11EdgeS003G029082P08AtanH3 q11EdgeS003G029082P08AtanH2 q11EdgeS003G029082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9cd7ffdef765839e : q11EdgeS003G029082P08AtanH1 = N3.frac (1068781026129735038275686451211446131447014746914104194906562053472973901534036570831451698153) (((99 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G029082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P08AtanH1_exact : hsum (-q11EdgeS003G029082P08AtanDown ^ 2) 1 5 = q11EdgeS003G029082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G029082P08AtanDown = N3.frac (-28268493925) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28268493925 : Int) * (-28268493925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (799107748787761905625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P08AtanDown ^ 2) = (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) := pow_two q11EdgeS003G029082P08AtanDown
  have hBridge8 : (q11EdgeS003G029082P08AtanDown ^ 2) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P08AtanDown ^ 2)) = N3.frac (-799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P08AtanH1 = N3.frac (1068781026129735038275686451211446131447014746914104194906562053472973901534036570831451698153) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9cd7ffdef765839e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P08AtanH2 = N3.frac (42384580709858313501359970640589623515798886876946766540628172258655019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_578621a1d63025a3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-799107748787761905625 : Int) * (42384580709858313501359970640589623515798886876946766540628172258655019 : Int) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (-6773969374873615274052872268705537588160564941510145429320103786139424741005210033382116375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P08AtanDown ^ 2)) * q11EdgeS003G029082P08AtanH2) = N3.frac (-6773969374873615274052872268705537588160564941510145429320103786139424741005210033382116375) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 304 : Nat) : Int) + (-6773969374873615274052872268705537588160564941510145429320103786139424741005210033382116375 : Int) * 3) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (1068781026129735038275686451211446131447014746914104194906562053472973901534036570831451698153 : Int) * 3 * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082P08AtanDown ^ 2)) * q11EdgeS003G029082P08AtanH2)) = N3.frac (1068781026129735038275686451211446131447014746914104194906562053472973901534036570831451698153) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (1068781026129735038275686451211446131447014746914104194906562053472973901534036570831451698153 : Int) * ((99 * 2 ^ 304 : Nat) : Int) = (1068781026129735038275686451211446131447014746914104194906562053472973901534036570831451698153 : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082P08AtanDown ^ 2)) * q11EdgeS003G029082P08AtanH2)) = q11EdgeS003G029082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P08AtanDown ^ 2) 1 4 q11EdgeS003G029082P08AtanH2 q11EdgeS003G029082P08AtanH1 q11EdgeS003G029082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_32b0fb93b3b77f02 : q11EdgeS003G029082P08AtanH0 = N3.frac (242945842140453233425863580024228532756095628405954896929554397757027959965760169878550664838181971257624861117212799) (((99 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G029082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P08AtanH0_exact : hsum (-q11EdgeS003G029082P08AtanDown ^ 2) 0 6 = q11EdgeS003G029082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G029082P08AtanDown = N3.frac (-28268493925) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28268493925 : Int) * (-28268493925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (799107748787761905625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P08AtanDown ^ 2) = (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) := pow_two q11EdgeS003G029082P08AtanDown
  have hBridge8 : (q11EdgeS003G029082P08AtanDown ^ 2) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P08AtanDown ^ 2)) = N3.frac (-799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P08AtanH0 = N3.frac (242945842140453233425863580024228532756095628405954896929554397757027959965760169878550664838181971257624861117212799) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_32b0fb93b3b77f02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P08AtanH1 = N3.frac (1068781026129735038275686451211446131447014746914104194906562053472973901534036570831451698153) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9cd7ffdef765839e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-799107748787761905625 : Int) * (1068781026129735038275686451211446131447014746914104194906562053472973901534036570831451698153 : Int) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (-854071199737606700112980595410077662835258330050054328375667681742443495378820779575107613918444269866149572810625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P08AtanDown ^ 2)) * q11EdgeS003G029082P08AtanH1) = N3.frac (-854071199737606700112980595410077662835258330050054328375667681742443495378820779575107613918444269866149572810625) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 380 : Nat) : Int) + (-854071199737606700112980595410077662835258330050054328375667681742443495378820779575107613918444269866149572810625 : Int) * 1) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (242945842140453233425863580024228532756095628405954896929554397757027959965760169878550664838181971257624861117212799 : Int) * 1 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082P08AtanDown ^ 2)) * q11EdgeS003G029082P08AtanH1)) = N3.frac (242945842140453233425863580024228532756095628405954896929554397757027959965760169878550664838181971257624861117212799) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (242945842140453233425863580024228532756095628405954896929554397757027959965760169878550664838181971257624861117212799 : Int) * ((99 * 2 ^ 380 : Nat) : Int) = (242945842140453233425863580024228532756095628405954896929554397757027959965760169878550664838181971257624861117212799 : Int) * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082P08AtanDown ^ 2)) * q11EdgeS003G029082P08AtanH1)) = q11EdgeS003G029082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P08AtanDown ^ 2) 0 5 q11EdgeS003G029082P08AtanH1 q11EdgeS003G029082P08AtanH0 q11EdgeS003G029082P08AtanH1_exact hBridge33
theorem q11EdgeS003G029082P08AtanP0_exact : (q11EdgeS003G029082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G029082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G029082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2617151079bc07b2 : q11EdgeS003G029082P08AtanP1 = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G029082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P08AtanP1_exact : (q11EdgeS003G029082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G029082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G029082P08AtanP1 = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2617151079bc07b2
  have hBridge2 : q11EdgeS003G029082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082P08AtanDown = N3.frac (-28268493925) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28268493925 : Int) * (-28268493925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (799107748787761905625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P08AtanDown ^ 2) = (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) := pow_two q11EdgeS003G029082P08AtanDown
  have hBridge10 : (q11EdgeS003G029082P08AtanDown ^ 2) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (799107748787761905625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (799107748787761905625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P08AtanP0 * (q11EdgeS003G029082P08AtanDown ^ 2)) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (799107748787761905625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (799107748787761905625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P08AtanP0 * (q11EdgeS003G029082P08AtanDown ^ 2)) = q11EdgeS003G029082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P08AtanDown ^ 2) 0 q11EdgeS003G029082P08AtanP0 q11EdgeS003G029082P08AtanP1 q11EdgeS003G029082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_94c2566ecfd0f087 : q11EdgeS003G029082P08AtanP2 = N3.frac (638573194172644789348933384953931406640625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G029082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P08AtanP2_exact : (q11EdgeS003G029082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G029082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G029082P08AtanP2 = N3.frac (638573194172644789348933384953931406640625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_94c2566ecfd0f087
  have hBridge2 : q11EdgeS003G029082P08AtanP1 = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2617151079bc07b2
  have hBridge3 : q11EdgeS003G029082P08AtanDown = N3.frac (-28268493925) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28268493925 : Int) * (-28268493925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (799107748787761905625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P08AtanDown ^ 2) = (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) := pow_two q11EdgeS003G029082P08AtanDown
  have hBridge10 : (q11EdgeS003G029082P08AtanDown ^ 2) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (799107748787761905625 : Int) * (799107748787761905625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (638573194172644789348933384953931406640625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P08AtanP1 * (q11EdgeS003G029082P08AtanDown ^ 2)) = N3.frac (638573194172644789348933384953931406640625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (638573194172644789348933384953931406640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (638573194172644789348933384953931406640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P08AtanP1 * (q11EdgeS003G029082P08AtanDown ^ 2)) = q11EdgeS003G029082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P08AtanDown ^ 2) 1 q11EdgeS003G029082P08AtanP1 q11EdgeS003G029082P08AtanP2 q11EdgeS003G029082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bba8125b099ebf18 : q11EdgeS003G029082P08AtanP3 = N3.frac (510288787631512537143046347956295676499552796793255529541015625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G029082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P08AtanP3_exact : (q11EdgeS003G029082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G029082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G029082P08AtanP3 = N3.frac (510288787631512537143046347956295676499552796793255529541015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bba8125b099ebf18
  have hBridge2 : q11EdgeS003G029082P08AtanP2 = N3.frac (638573194172644789348933384953931406640625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_94c2566ecfd0f087
  have hBridge3 : q11EdgeS003G029082P08AtanDown = N3.frac (-28268493925) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28268493925 : Int) * (-28268493925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (799107748787761905625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P08AtanDown ^ 2) = (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) := pow_two q11EdgeS003G029082P08AtanDown
  have hBridge10 : (q11EdgeS003G029082P08AtanDown ^ 2) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (638573194172644789348933384953931406640625 : Int) * (799107748787761905625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (510288787631512537143046347956295676499552796793255529541015625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P08AtanP2 * (q11EdgeS003G029082P08AtanDown ^ 2)) = N3.frac (510288787631512537143046347956295676499552796793255529541015625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (510288787631512537143046347956295676499552796793255529541015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (510288787631512537143046347956295676499552796793255529541015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P08AtanP2 * (q11EdgeS003G029082P08AtanDown ^ 2)) = q11EdgeS003G029082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P08AtanDown ^ 2) 2 q11EdgeS003G029082P08AtanP2 q11EdgeS003G029082P08AtanP3 q11EdgeS003G029082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f450a317cb4852d4 : q11EdgeS003G029082P08AtanP4 = N3.frac (407775724315854305153817367535864624753442464787796288462221834825361450347900390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G029082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P08AtanP4_exact : (q11EdgeS003G029082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G029082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G029082P08AtanP4 = N3.frac (407775724315854305153817367535864624753442464787796288462221834825361450347900390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f450a317cb4852d4
  have hBridge2 : q11EdgeS003G029082P08AtanP3 = N3.frac (510288787631512537143046347956295676499552796793255529541015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bba8125b099ebf18
  have hBridge3 : q11EdgeS003G029082P08AtanDown = N3.frac (-28268493925) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28268493925 : Int) * (-28268493925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (799107748787761905625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P08AtanDown ^ 2) = (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) := pow_two q11EdgeS003G029082P08AtanDown
  have hBridge10 : (q11EdgeS003G029082P08AtanDown ^ 2) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (510288787631512537143046347956295676499552796793255529541015625 : Int) * (799107748787761905625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (407775724315854305153817367535864624753442464787796288462221834825361450347900390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P08AtanP3 * (q11EdgeS003G029082P08AtanDown ^ 2)) = N3.frac (407775724315854305153817367535864624753442464787796288462221834825361450347900390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (407775724315854305153817367535864624753442464787796288462221834825361450347900390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (407775724315854305153817367535864624753442464787796288462221834825361450347900390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P08AtanP3 * (q11EdgeS003G029082P08AtanDown ^ 2)) = q11EdgeS003G029082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P08AtanDown ^ 2) 3 q11EdgeS003G029082P08AtanP3 q11EdgeS003G029082P08AtanP4 q11EdgeS003G029082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f0da94b1edc5fc53 : q11EdgeS003G029082P08AtanP5 = N3.frac (325856741068341356142243827002704517712862190611942571795835838947024635297035222886139893436431884765625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G029082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P08AtanP5_exact : (q11EdgeS003G029082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G029082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G029082P08AtanP5 = N3.frac (325856741068341356142243827002704517712862190611942571795835838947024635297035222886139893436431884765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f0da94b1edc5fc53
  have hBridge2 : q11EdgeS003G029082P08AtanP4 = N3.frac (407775724315854305153817367535864624753442464787796288462221834825361450347900390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f450a317cb4852d4
  have hBridge3 : q11EdgeS003G029082P08AtanDown = N3.frac (-28268493925) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28268493925 : Int) * (-28268493925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (799107748787761905625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P08AtanDown ^ 2) = (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) := pow_two q11EdgeS003G029082P08AtanDown
  have hBridge10 : (q11EdgeS003G029082P08AtanDown ^ 2) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (407775724315854305153817367535864624753442464787796288462221834825361450347900390625 : Int) * (799107748787761905625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (325856741068341356142243827002704517712862190611942571795835838947024635297035222886139893436431884765625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P08AtanP4 * (q11EdgeS003G029082P08AtanDown ^ 2)) = N3.frac (325856741068341356142243827002704517712862190611942571795835838947024635297035222886139893436431884765625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (325856741068341356142243827002704517712862190611942571795835838947024635297035222886139893436431884765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (325856741068341356142243827002704517712862190611942571795835838947024635297035222886139893436431884765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P08AtanP4 * (q11EdgeS003G029082P08AtanDown ^ 2)) = q11EdgeS003G029082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P08AtanDown ^ 2) 4 q11EdgeS003G029082P08AtanP4 q11EdgeS003G029082P08AtanP5 q11EdgeS003G029082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e4c20c76e032b0d0 : q11EdgeS003G029082P08AtanP6 = N3.frac (260394646782438902506843217335643592781994758676537056302574558279598566541313848162634415750479239444272112905979156494140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G029082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P08AtanP6_exact : (q11EdgeS003G029082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G029082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G029082P08AtanP6 = N3.frac (260394646782438902506843217335643592781994758676537056302574558279598566541313848162634415750479239444272112905979156494140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e4c20c76e032b0d0
  have hBridge2 : q11EdgeS003G029082P08AtanP5 = N3.frac (325856741068341356142243827002704517712862190611942571795835838947024635297035222886139893436431884765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f0da94b1edc5fc53
  have hBridge3 : q11EdgeS003G029082P08AtanDown = N3.frac (-28268493925) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28268493925 : Int) * (-28268493925 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (799107748787761905625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P08AtanDown ^ 2) = (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanDown) := pow_two q11EdgeS003G029082P08AtanDown
  have hBridge10 : (q11EdgeS003G029082P08AtanDown ^ 2) = N3.frac (799107748787761905625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (325856741068341356142243827002704517712862190611942571795835838947024635297035222886139893436431884765625 : Int) * (799107748787761905625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (260394646782438902506843217335643592781994758676537056302574558279598566541313848162634415750479239444272112905979156494140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P08AtanP5 * (q11EdgeS003G029082P08AtanDown ^ 2)) = N3.frac (260394646782438902506843217335643592781994758676537056302574558279598566541313848162634415750479239444272112905979156494140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (260394646782438902506843217335643592781994758676537056302574558279598566541313848162634415750479239444272112905979156494140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (260394646782438902506843217335643592781994758676537056302574558279598566541313848162634415750479239444272112905979156494140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P08AtanP5 * (q11EdgeS003G029082P08AtanDown ^ 2)) = q11EdgeS003G029082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P08AtanDown ^ 2) 5 q11EdgeS003G029082P08AtanP5 q11EdgeS003G029082P08AtanP6 q11EdgeS003G029082P08AtanP5_exact hBridge19
def q11EdgeS003G029082P08AtanSeries : QI := ⟨((-6745826460055190092600658372850851992724900596163559237048750918929764414695442964560206503509685115122129309349682679176262975703839916377526610694975 : Rat) / (1287 * 2 ^ 494)), ((-6745826459993864369588724789297470013094265779751390952900022058234905541020539962351999199283049257584997639335752124529851585155267353076511054490817 : Rat) / (1287 * 2 ^ 494))⟩
def q11EdgeS003G029082P08AtanShifted : QI := ⟨((11336406002666309897176887404094870312149220583314612758096501036296994229702022475974815306276833367861612503684876436192219048268793428867086122920210640939575820981 : Rat) / (613689422607421875 * 2 ^ 494)), ((2267281200539110456138807601555004970780591349383470302650254129229719178436658325586228500745562053775020009503797795435905653379172982553428071148574447645535000847 : Rat) / (122737884521484375 * 2 ^ 494))⟩
def q11EdgeS003G029082P08AtanPositive : QI := ⟨((7593614577257097095294963662940758832143493660537095505972830861523989879892677658834805847137682593304974339464066502707749074326600343522970408780827999162379511537 : Rat) / (122737884521484375 * 2 ^ 494)), ((37968072886314727860148909949018975343166052733270396169218081956909434572536678344842772582665211678206126192507676076669909951992622042283126649566615812755824688459 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS003G029082P08AtanValue : QI := ⟨((665000373927 : Rat) / 549755813888), ((83125046741 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_1ff8886ad3b271e2 : q11EdgeS003G029082P08AtanSeries.lo = N3.frac (-6745826460055190092600658372850851992724900596163559237048750918929764414695442964560206503509685115122129309349682679176262975703839916377526610694975) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G029082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11ae46d3d1f40221 : q11EdgeS003G029082P08AtanSeries.hi = N3.frac (-6745826459993864369588724789297470013094265779751390952900022058234905541020539962351999199283049257584997639335752124529851585155267353076511054490817) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G029082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P08AtanSeries_exact : atser q11EdgeS003G029082P08AtanRatio = q11EdgeS003G029082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G029082P08AtanRatio q11EdgeS003G029082P08AtanDown q11EdgeS003G029082P08AtanUp q11EdgeS003G029082P08AtanH0 q11EdgeS003G029082P08AtanP6 q11EdgeS003G029082P08AtanSeries
    q11EdgeS003G029082P08AtanDown_exact q11EdgeS003G029082P08AtanUp_exact q11EdgeS003G029082P08AtanH0_exact q11EdgeS003G029082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P08AtanDown = N3.frac (-28268493925) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G029082P08AtanUp = N3.frac (-113073975699) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G029082P08AtanH0 = N3.frac (242945842140453233425863580024228532756095628405954896929554397757027959965760169878550664838181971257624861117212799) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_32b0fb93b3b77f02
  have hBridge7 : q11EdgeS003G029082P08AtanP6 = N3.frac (260394646782438902506843217335643592781994758676537056302574558279598566541313848162634415750479239444272112905979156494140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e4c20c76e032b0d0
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-28268493925 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28268493924 rfl
  have hBridge11 : q11EdgeS003G029082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-28268493925 : Int) * (242945842140453233425863580024228532756095628405954896929554397757027959965760169878550664838181971257624861117212799 : Int) * (((99 * 2 ^ 418 : Nat) : Int) : Int) = (-6867713062651411225845631549793655631027352778312793437677109645951578512347234570218777456782858162540692996420898721463746075 : Int) * 274877906944 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanH0) = N3.frac (-6867713062651411225845631549793655631027352778312793437677109645951578512347234570218777456782858162540692996420898721463746075) (((99 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G029082P08AtanDown) = N3.frac (28268493925) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-28268493925) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (28268493925 : Int) * (260394646782438902506843217335643592781994758676537056302574558279598566541313848162634415750479239444272112905979156494140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (7360964490671894912198364760180095588522992685029528816126711862586390529711838778303803393638346696069026599729585881531238555908203125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G029082P08AtanDown) * q11EdgeS003G029082P08AtanP6) = N3.frac (7360964490671894912198364760180095588522992685029528816126711862586390529711838778303803393638346696069026599729585881531238555908203125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7360964490671894912198364760180095588522992685029528816126711862586390529711838778303803393638346696069026599729585881531238555908203125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (7360964490671894912198364760180095588522992685029528816126711862586390529711838778303803393638346696069026599729585881531238555908203125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G029082P08AtanDown) * q11EdgeS003G029082P08AtanP6) / (13 : Rat)) = N3.frac (7360964490671894912198364760180095588522992685029528816126711862586390529711838778303803393638346696069026599729585881531238555908203125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-6867713062651411225845631549793655631027352778312793437677109645951578512347234570218777456782858162540692996420898721463746075 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (7360964490671894912198364760180095588522992685029528816126711862586390529711838778303803393638346696069026599729585881531238555908203125 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (-6745826460055190092600658372850851992724900596163559237048750918929764414695442964560206503509685115122129309349682679176262975703839916377526610694975 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanH0) - (((-q11EdgeS003G029082P08AtanDown) * q11EdgeS003G029082P08AtanP6) / (13 : Rat))) = N3.frac (-6745826460055190092600658372850851992724900596163559237048750918929764414695442964560206503509685115122129309349682679176262975703839916377526610694975) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-6867713062651411225845631549793655631027352778312793437677109645951578512347234570218777456782858162540692996420898721463746075 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (7360964490671894912198364760180095588522992685029528816126711862586390529711838778303803393638346696069026599729585881531238555908203125 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (-6745826460053732621631505337658236716502384937237031684497115072224171325746650859235323559431580962050188916703861011909516517699296731143456786476225 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanH0) + (((-q11EdgeS003G029082P08AtanDown) * q11EdgeS003G029082P08AtanP6) / (13 : Rat))) = N3.frac (-6745826460053732621631505337658236716502384937237031684497115072224171325746650859235323559431580962050188916703861011909516517699296731143456786476225) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-113073975699 : Int) * 274877906944 - (-28268493925 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G029082P08AtanUp - q11EdgeS003G029082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-6745826460053732621631505337658236716502384937237031684497115072224171325746650859235323559431580962050188916703861011909516517699296731143456786476225 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 494 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (-6745826459993864369588724789297470013094265779751390952900022058234905541020539962351999199283049257584997639335752124529851585155267353076511054490817 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanH0) + (((-q11EdgeS003G029082P08AtanDown) * q11EdgeS003G029082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G029082P08AtanUp - q11EdgeS003G029082P08AtanDown)) = N3.frac (-6745826459993864369588724789297470013094265779751390952900022058234905541020539962351999199283049257584997639335752124529851585155267353076511054490817) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G029082P08AtanSeries.lo = N3.frac (-6745826460055190092600658372850851992724900596163559237048750918929764414695442964560206503509685115122129309349682679176262975703839916377526610694975) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1ff8886ad3b271e2
  have hBridge53 : q11EdgeS003G029082P08AtanSeries.hi = N3.frac (-6745826459993864369588724789297470013094265779751390952900022058234905541020539962351999199283049257584997639335752124529851585155267353076511054490817) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_11ae46d3d1f40221
  have hInt54 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-6745826460055190092600658372850851992724900596163559237048750918929764414695442964560206503509685115122129309349682679176262975703839916377526610694975 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (-6745826460055190092600658372850851992724900596163559237048750918929764414695442964560206503509685115122129309349682679176262975703839916377526610694975 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanH0) - (((-q11EdgeS003G029082P08AtanDown) * q11EdgeS003G029082P08AtanP6) / (13 : Rat))) = q11EdgeS003G029082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-6745826459993864369588724789297470013094265779751390952900022058234905541020539962351999199283049257584997639335752124529851585155267353076511054490817 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (-6745826459993864369588724789297470013094265779751390952900022058234905541020539962351999199283049257584997639335752124529851585155267353076511054490817 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G029082P08AtanDown * q11EdgeS003G029082P08AtanH0) + (((-q11EdgeS003G029082P08AtanDown) * q11EdgeS003G029082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G029082P08AtanUp - q11EdgeS003G029082P08AtanDown)) = q11EdgeS003G029082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_af6e037e3cd376d3 : q11EdgeS003G029082P08AtanShifted.lo = N3.frac (11336406002666309897176887404094870312149220583314612758096501036296994229702022475974815306276833367861612503684876436192219048268793428867086122920210640939575820981) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G029082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1785964a86f72b61 : q11EdgeS003G029082P08AtanShifted.hi = N3.frac (2267281200539110456138807601555004970780591349383470302650254129229719178436658325586228500745562053775020009503797795435905653379172982553428071148574447645535000847) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G029082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P08AtanShifted_exact : atanS q11EdgeS003G029082P08AtanReduced = q11EdgeS003G029082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G029082P08AtanReduced q11EdgeS003G029082P08AtanRatio q11EdgeS003G029082P08AtanIndex q11EdgeS003G029082P08AtanSeries q11EdgeS003G029082P08AtanShifted
    q11EdgeS003G029082P08AtanIndex_exact q11EdgeS003G029082P08AtanRatio_exact q11EdgeS003G029082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G029082P08AtanSeries.lo = N3.frac (-6745826460055190092600658372850851992724900596163559237048750918929764414695442964560206503509685115122129309349682679176262975703839916377526610694975) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1ff8886ad3b271e2
  have hBridge9 : q11EdgeS003G029082P08AtanSeries.hi = N3.frac (-6745826459993864369588724789297470013094265779751390952900022058234905541020539962351999199283049257584997639335752124529851585155267353076511054490817) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_11ae46d3d1f40221
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (-6745826460055190092600658372850851992724900596163559237048750918929764414695442964560206503509685115122129309349682679176262975703839916377526610694975 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (11336406002666309897176887404094870312149220583314612758096501036296994229702022475974815306276833367861612503684876436192219048268793428867086122920210640939575820981 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G029082P08AtanSeries.lo) = N3.frac (11336406002666309897176887404094870312149220583314612758096501036296994229702022475974815306276833367861612503684876436192219048268793428867086122920210640939575820981) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (-6745826459993864369588724789297470013094265779751390952900022058234905541020539962351999199283049257584997639335752124529851585155267353076511054490817 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (2267281200539110456138807601555004970780591349383470302650254129229719178436658325586228500745562053775020009503797795435905653379172982553428071148574447645535000847 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G029082P08AtanSeries.hi) = N3.frac (2267281200539110456138807601555004970780591349383470302650254129229719178436658325586228500745562053775020009503797795435905653379172982553428071148574447645535000847) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G029082P08AtanShifted.lo = N3.frac (11336406002666309897176887404094870312149220583314612758096501036296994229702022475974815306276833367861612503684876436192219048268793428867086122920210640939575820981) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_af6e037e3cd376d3
  have hBridge21 : q11EdgeS003G029082P08AtanShifted.hi = N3.frac (2267281200539110456138807601555004970780591349383470302650254129229719178436658325586228500745562053775020009503797795435905653379172982553428071148574447645535000847) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1785964a86f72b61
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (11336406002666309897176887404094870312149220583314612758096501036296994229702022475974815306276833367861612503684876436192219048268793428867086122920210640939575820981 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (11336406002666309897176887404094870312149220583314612758096501036296994229702022475974815306276833367861612503684876436192219048268793428867086122920210640939575820981 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G029082P08AtanSeries.lo) = q11EdgeS003G029082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (2267281200539110456138807601555004970780591349383470302650254129229719178436658325586228500745562053775020009503797795435905653379172982553428071148574447645535000847 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (2267281200539110456138807601555004970780591349383470302650254129229719178436658325586228500745562053775020009503797795435905653379172982553428071148574447645535000847 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G029082P08AtanSeries.hi) = q11EdgeS003G029082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G029082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_76aea69ebb6b8a89 : q11EdgeS003G029082P08AtanPositive.lo = N3.frac (7593614577257097095294963662940758832143493660537095505972830861523989879892677658834805847137682593304974339464066502707749074326600343522970408780827999162379511537) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G029082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3924a39646cfd04c : q11EdgeS003G029082P08AtanPositive.hi = N3.frac (37968072886314727860148909949018975343166052733270396169218081956909434572536678344842772582665211678206126192507676076669909951992622042283126649566615812755824688459) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G029082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P08AtanPositive_exact : atanP q11EdgeS003G029082P08AtanMagnitude = q11EdgeS003G029082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G029082P08AtanMagnitude q11EdgeS003G029082P08AtanReduced q11EdgeS003G029082P08AtanShifted q11EdgeS003G029082P08AtanPositive
    q11EdgeS003G029082P08AtanReduced_exact q11EdgeS003G029082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P08AtanMagnitude = N3.frac (5547510483501575626679) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (1 : Int) * 2095497579050000000000 < (5547510483501575626679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3452012904451575626678 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G029082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G029082P08AtanShifted.lo = N3.frac (11336406002666309897176887404094870312149220583314612758096501036296994229702022475974815306276833367861612503684876436192219048268793428867086122920210640939575820981) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_af6e037e3cd376d3
  have hBridge24 : q11EdgeS003G029082P08AtanShifted.hi = N3.frac (2267281200539110456138807601555004970780591349383470302650254129229719178436658325586228500745562053775020009503797795435905653379172982553428071148574447645535000847) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1785964a86f72b61
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) - (2267281200539110456138807601555004970780591349383470302650254129229719178436658325586228500745562053775020009503797795435905653379172982553428071148574447645535000847 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (7593614577257097095294963662940758832143493660537095505972830861523989879892677658834805847137682593304974339464066502707749074326600343522970408780827999162379511537 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082P08AtanShifted.hi) = N3.frac (7593614577257097095294963662940758832143493660537095505972830861523989879892677658834805847137682593304974339464066502707749074326600343522970408780827999162379511537) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (11336406002666309897176887404094870312149220583314612758096501036296994229702022475974815306276833367861612503684876436192219048268793428867086122920210640939575820981 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (37968072886314727860148909949018975343166052733270396169218081956909434572536678344842772582665211678206126192507676076669909951992622042283126649566615812755824688459 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082P08AtanShifted.lo) = N3.frac (37968072886314727860148909949018975343166052733270396169218081956909434572536678344842772582665211678206126192507676076669909951992622042283126649566615812755824688459) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G029082P08AtanPositive.lo = N3.frac (7593614577257097095294963662940758832143493660537095505972830861523989879892677658834805847137682593304974339464066502707749074326600343522970408780827999162379511537) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_76aea69ebb6b8a89
  have hBridge46 : q11EdgeS003G029082P08AtanPositive.hi = N3.frac (37968072886314727860148909949018975343166052733270396169218081956909434572536678344842772582665211678206126192507676076669909951992622042283126649566615812755824688459) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3924a39646cfd04c
  have hInt47 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (7593614577257097095294963662940758832143493660537095505972830861523989879892677658834805847137682593304974339464066502707749074326600343522970408780827999162379511537 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (7593614577257097095294963662940758832143493660537095505972830861523989879892677658834805847137682593304974339464066502707749074326600343522970408780827999162379511537 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082P08AtanShifted.hi) = q11EdgeS003G029082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (37968072886314727860148909949018975343166052733270396169218081956909434572536678344842772582665211678206126192507676076669909951992622042283126649566615812755824688459 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (37968072886314727860148909949018975343166052733270396169218081956909434572536678344842772582665211678206126192507676076669909951992622042283126649566615812755824688459 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082P08AtanShifted.lo) = q11EdgeS003G029082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G029082P08AtanValue_exact : atanI q11EdgeS003G029082P08AtanArgument = q11EdgeS003G029082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G029082P08AtanArgument q11EdgeS003G029082P08AtanMagnitude q11EdgeS003G029082P08AtanPositive q11EdgeS003G029082P08AtanValue
    q11EdgeS003G029082P08AtanMagnitude_exact q11EdgeS003G029082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P08AtanArgument = N3.frac (5547510483501575626679) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (0 : Int) * 2095497579050000000000 ≤ (5547510483501575626679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5547510483501575626679 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G029082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082P08AtanPositive.lo = N3.frac (7593614577257097095294963662940758832143493660537095505972830861523989879892677658834805847137682593304974339464066502707749074326600343522970408780827999162379511537) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_76aea69ebb6b8a89
  have hBridge10 : q11EdgeS003G029082P08AtanPositive.hi = N3.frac (37968072886314727860148909949018975343166052733270396169218081956909434572536678344842772582665211678206126192507676076669909951992622042283126649566615812755824688459) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3924a39646cfd04c
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1330000747854 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) ≤ (7593614577257097095294963662940758832143493660537095505972830861523989879892677658834805847137682593304974339464066502707749074326600343522970408780827999162379511537 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 994670441785076240561083545329052723818859550452568076543979130544917965748547191960147730754716578140101639958306176532679216158104959133732096905061271518641651712 rfl
  have hInt13 : (7593614577257097095294963662940758832143493660537095505972830861523989879892677658834805847137682593304974339464066502707749074326600343522970408780827999162379511537 : Int) * 1099511627776 < ((1330000747854 : Int)+1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5282970783615989387232847133958142644147462027062772347136856817951728015284325234750530323374524307614112829343647454196135697434463827099385803894938728481358348287 rfl
  have hBridge14 : (rdn q11EdgeS003G029082P08AtanPositive.lo) = N3.frac (1330000747854) 1099511627776 := root129_rdn_cert (1330000747854 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1330000747856 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (37968072886314727860148909949018975343166052733270396169218081956909434572536678344842772582665211678206126192507676076669909951992622042283126649566615812755824688459 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5737486955470873387904765272616795478656662817246220913530808397071588082153888625077668369283214131082715024984349874781424150175899761816363310778027632843171037183 rfl
  have hInt17 : (37968072886314727860148909949018975343166052733270396169218081956909434572536678344842772582665211678206126192507676076669909951992622042283126649566615812755824688459 : Int) * 1099511627776 ≤ (1330000747856 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25650719171534454751064888123819181361174945070330481204873371345411641823010473508475721901362990297688357321525418278862650417786944169349226193221972367156828962816 rfl
  have hBridge18 : (rup q11EdgeS003G029082P08AtanPositive.hi) = N3.frac (1330000747856) 1099511627776 := root129_rup_cert (1330000747856 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G029082P08AtanValue.lo = N3.frac (665000373927) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G029082P08AtanValue.hi = N3.frac (83125046741) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1330000747854 : Int) * 549755813888 = (665000373927 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G029082P08AtanPositive.lo) = q11EdgeS003G029082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1330000747856 : Int) * 68719476736 = (83125046741 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G029082P08AtanPositive.hi) = q11EdgeS003G029082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G029082P08 : EV := ⟨⟨((-239275267717 : Rat) / 549755813888), ((-478550535417 : Rat) / 1099511627776)⟩, ⟨((9459694551 : Rat) / 68719476736), ((75677556415 : Rat) / 549755813888)⟩, ⟨((665000373927 : Rat) / 549755813888), ((83125046741 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G029082P08AtU_exact : edge q11EdgeS003G029082P08U q11EdgeS003G029082Y = q11EdgeS003G029082P08 := by
  refine q11Edge082_exact q11EdgeS003G029082P08U q11EdgeS003G029082Y q11EdgeS003G029082P08LogArgument q11EdgeS003G029082P08AtanArgument q11EdgeS003G029082P08LogValue q11EdgeS003G029082P08AtanValue q11EdgeS003G029082P08
    q11EdgeS003G029082P08LogArgument_exact q11EdgeS003G029082P08AtanArgument_exact q11EdgeS003G029082P08LogValue_exact q11EdgeS003G029082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P08U = N3.frac (5547510483501575626679) (5167468587700631605000) := rfl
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
  have hInt18 : (0 : Int) * 5167468587700631605000 ≤ (5547510483501575626679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5547510483501575626679 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G029082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1033493717540126321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033493717540126320 rfl
  have hInt22 : (0 : Int) * 1033493717540126321 ≤ (419099515810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419099515810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G029082P08LogValue.lo = N3.frac (9459694551) (34359738368) := rfl
  have hBridge25 : q11EdgeS003G029082P08LogValue.hi = N3.frac (75677556415) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (9459694551 : Int) * (68719476736 : Int) = (9459694551 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P08LogValue.lo) = N3.frac (9459694551) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (75677556415 : Int) * (549755813888 : Int) = (75677556415 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P08LogValue.hi) = N3.frac (75677556415) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G029082P08AtanValue.lo = N3.frac (665000373927) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G029082P08AtanValue.hi = N3.frac (83125046741) (68719476736) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((9459694551 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-59259782185 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P08LogValue.lo) - (1 : Rat)) = N3.frac (-59259782185) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (71021147479300865862460768256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5547510483501575626679 : Int) * (-59259782185 : Int) * (71021147479300865862460768256000 : Int) = (-65748852584261481548260482982723 : Int) * 5167468587700631605000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS003G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P08LogValue.lo) - (1 : Rat))) = N3.frac (-65748852584261481548260482982723) (71021147479300865862460768256000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (419099515810000000 : Int) * (665000373927 : Int) * (4438821717456304116403798016 : Int) = (2177354177549020689733359375 : Int) * 1033493717540126321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G029082Y * q11EdgeS003G029082P08AtanValue.lo) = N3.frac (2177354177549020689733359375) (4438821717456304116403798016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (71021147479300865862460768256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (71021147479300865862460768256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-65748852584261481548260482982723 : Int) * 4438821717456304116403798016 + (2177354177549020689733359375 : Int) * 71021147479300865862460768256000) * (71021147479300865862460768256000 : Int) = (-30911185743477150512526732982723 : Int) * 71021147479300865862460768256000 * 4438821717456304116403798016 := rfl
  have hBridge57 : ((q11EdgeS003G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P08AtanValue.lo)) = N3.frac (-30911185743477150512526732982723) (71021147479300865862460768256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((75677556415 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-474078257473 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P08LogValue.hi) - (1 : Rat)) = N3.frac (-474078257473) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5547510483501575626679 : Int) * (-474078257473 : Int) * (2840845899172034634498430730240000 : Int) = (-2629954103331626688545908289922167 : Int) * 5167468587700631605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2629954103331626688545908289922167) (2840845899172034634498430730240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (554852714682038014550474752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (419099515810000000 : Int) * (83125046741 : Int) * (554852714682038014550474752 : Int) = (272169272194036863087578125 : Int) * 1033493717540126321 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G029082Y * q11EdgeS003G029082P08AtanValue.hi) = N3.frac (272169272194036863087578125) (554852714682038014550474752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (554852714682038014550474752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2629954103331626688545908289922167 : Int) * 554852714682038014550474752 + (272169272194036863087578125 : Int) * 2840845899172034634498430730240000) * (2840845899172034634498430730240000 : Int) = (-1236447429698157949537508289922167 : Int) * 2840845899172034634498430730240000 * 554852714682038014550474752 := rfl
  have hBridge77 : ((q11EdgeS003G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P08AtanValue.hi)) = N3.frac (-1236447429698157949537508289922167) (2840845899172034634498430730240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (71021147479300865862460768256000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-478550535434 : Int) * 71021147479300865862460768256000 ≤ (-30911185743477150512526732982723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59662256169991989178716968189952 rfl
  have hInt80 : (-30911185743477150512526732982723 : Int) * 1099511627776 < ((-478550535434 : Int)+1) * 71021147479300865862460768256000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11358891309308876683743800066047 rfl
  have hBridge81 : (rdn ((q11EdgeS003G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P08AtanValue.lo))) = N3.frac (-478550535434) 1099511627776 := root129_rdn_cert (-478550535434 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2840845899172034634498430730240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-478550535417 : Int)-1) * 2840845899172034634498430730240000 < (-1236447429698157949537508289922167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1933845786923753617720749125009407 rfl
  have hInt84 : (-1236447429698157949537508289922167 : Int) * 1099511627776 ≤ (-478550535417 : Int) * 2840845899172034634498430730240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 907000112248281016777681605230592 rfl
  have hBridge85 : (rup ((q11EdgeS003G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P08AtanValue.hi))) = N3.frac (-478550535417) 1099511627776 := root129_rup_cert (-478550535417 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G029082P08.g.lo = N3.frac (-239275267717) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-478550535434 : Int) * 549755813888 = (-239275267717 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P08AtanValue.lo))) = q11EdgeS003G029082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G029082P08.g.hi = N3.frac (-478550535417) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-478550535417 : Int) * 1099511627776 = (-478550535417 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P08AtanValue.hi))) = q11EdgeS003G029082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G029082P08.l.lo = N3.frac (9459694551) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9459694551 : Int) * 68719476736 = (9459694551 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P08LogValue.lo) = q11EdgeS003G029082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G029082P08.l.hi = N3.frac (75677556415) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (75677556415 : Int) * 549755813888 = (75677556415 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P08LogValue.hi) = q11EdgeS003G029082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G029082P08.a.lo = N3.frac (665000373927) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (665000373927 : Int) * 549755813888 = (665000373927 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G029082P08AtanValue.lo = q11EdgeS003G029082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G029082P08.a.hi = N3.frac (83125046741) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (83125046741 : Int) * 68719476736 = (83125046741 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G029082P08AtanValue.hi = q11EdgeS003G029082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G029082P08_exact : edge (q11EdgeS003G029082X - pinnedEdge 8) q11EdgeS003G029082Y = q11EdgeS003G029082P08 := by
  rw [q11EdgeS003G029082P08U_exact]
  exact q11EdgeS003G029082P08AtU_exact

end Li2Lean.P0.Q11Data
end
