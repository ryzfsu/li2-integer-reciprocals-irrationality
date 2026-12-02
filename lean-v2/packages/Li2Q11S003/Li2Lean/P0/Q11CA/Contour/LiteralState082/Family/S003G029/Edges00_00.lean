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
def q11EdgeS003G029082P00U : Rat := ((10714979071202207231679 : Rat) / 5167468587700631605000)
def q11EdgeS003G029082P00LogArgument : Rat := ((119201886600105726550834054144961284781159041 : Rat) / 26702731604872760189284668915924876025000000)
def q11EdgeS003G029082P00AtanArgument : Rat := ((10714979071202207231679 : Rat) / 2095497579050000000000)
theorem q11EdgeS003G029082P00U_exact : q11EdgeS003G029082X - pinnedEdge 0 = q11EdgeS003G029082P00U := by
  have hBridge1 : q11EdgeS003G029082X = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12006846218127365132929 : Int) * 32 - (8 : Int) * 5167468587700631605000) * (5167468587700631605000 : Int) = (10714979071202207231679 : Int) * 5167468587700631605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G029082X - pinnedEdge 0) = N3.frac (10714979071202207231679) (5167468587700631605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G029082P00U = N3.frac (10714979071202207231679) (5167468587700631605000) := rfl
  have hInt9 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10714979071202207231679 : Int) * 5167468587700631605000 = (10714979071202207231679 : Int) * 5167468587700631605000 := rfl
  have hBridge12 : (q11EdgeS003G029082X - pinnedEdge 0) = q11EdgeS003G029082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G029082P00LogArgument_exact : q11EdgeS003G029082P00U ^ 2 + q11EdgeS003G029082Y ^ 2 = q11EdgeS003G029082P00LogArgument := by
  have hBridge1 : q11EdgeS003G029082P00U = N3.frac (10714979071202207231679) (5167468587700631605000) := rfl
  have hInt2 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10714979071202207231679 : Int) * (10714979071202207231679 : Int) * (26702731604872760189284668915924876025000000 : Int) = (114810776496301315551931554144961284781159041 : Int) * 5167468587700631605000 * 5167468587700631605000 := rfl
  have hBridge6 : (q11EdgeS003G029082P00U * q11EdgeS003G029082P00U) = N3.frac (114810776496301315551931554144961284781159041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P00U ^ 2) = (q11EdgeS003G029082P00U * q11EdgeS003G029082P00U) := pow_two q11EdgeS003G029082P00U
  have hBridge8 : (q11EdgeS003G029082P00U ^ 2) = N3.frac (114810776496301315551931554144961284781159041) (26702731604872760189284668915924876025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((114810776496301315551931554144961284781159041 : Int) * 1068109264194910407571386756636995041 + (175644404152176439956100000000000000 : Int) * 26702731604872760189284668915924876025000000) * (26702731604872760189284668915924876025000000 : Int) = (119201886600105726550834054144961284781159041 : Int) * 26702731604872760189284668915924876025000000 * 1068109264194910407571386756636995041 := rfl
  have hBridge21 : ((q11EdgeS003G029082P00U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = N3.frac (119201886600105726550834054144961284781159041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G029082P00LogArgument = N3.frac (119201886600105726550834054144961284781159041) (26702731604872760189284668915924876025000000) := rfl
  have hInt23 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119201886600105726550834054144961284781159041 : Int) * 26702731604872760189284668915924876025000000 = (119201886600105726550834054144961284781159041 : Int) * 26702731604872760189284668915924876025000000 := rfl
  have hBridge26 : ((q11EdgeS003G029082P00U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = q11EdgeS003G029082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G029082P00AtanArgument_exact : q11EdgeS003G029082P00U / q11EdgeS003G029082Y = q11EdgeS003G029082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G029082P00U = N3.frac (10714979071202207231679) (5167468587700631605000) := rfl
  have hBridge2 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (419099515810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10714979071202207231679 : Int) * 1033493717540126321 * (2095497579050000000000 : Int) = (10714979071202207231679 : Int) * 5167468587700631605000 * (419099515810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G029082P00U / q11EdgeS003G029082Y) = N3.frac (10714979071202207231679) (2095497579050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G029082P00AtanArgument = N3.frac (10714979071202207231679) (2095497579050000000000) := rfl
  have hInt10 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10714979071202207231679 : Int) * 2095497579050000000000 = (10714979071202207231679 : Int) * 2095497579050000000000 := rfl
  have hBridge13 : (q11EdgeS003G029082P00U / q11EdgeS003G029082Y) = q11EdgeS003G029082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G029082P00LogK : Int := 2
def q11EdgeS003G029082P00LogDown : Rat := ((1227064166215 : Rat) / 1099511627776)
def q11EdgeS003G029082P00LogUp : Rat := ((153383020777 : Rat) / 137438953472)
def q11EdgeS003G029082P00LogY : Rat := ((127552538439 : Rat) / 2326575793991)
theorem q11EdgeS003G029082P00LogK_exact : logRed q11EdgeS003G029082P00LogArgument = q11EdgeS003G029082P00LogK := by
  have hBridge1 : q11EdgeS003G029082P00LogArgument = N3.frac (119201886600105726550834054144961284781159041) (26702731604872760189284668915924876025000000) := rfl
  have hInt2 : (26702731604872760189284668915924876025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1206499083206999830315556900451483944458561 : Int) * 119201886600105726550834054144961284781159041 + (-5385852242671995051348399549578194621006191 : Int) * 26702731604872760189284668915924876025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G029082P00LogArgument.num = (119201886600105726550834054144961284781159041 : Int) ∧ q11EdgeS003G029082P00LogArgument.den = (26702731604872760189284668915924876025000000 : Nat) := N3.canonical hInt2 (1206499083206999830315556900451483944458561) (-5385852242671995051348399549578194621006191) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 119201886600105726550834054144961284781159041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (119201886600105726550834054144961284781159041 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 119201886600105726550834054144961284781159041 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26702731604872760189284668915924876025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26702731604872760189284668915924876025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26702731604872760189284668915924876025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (106810926419491040757138675663699504100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119201886600105726550834054144961284781159041 : Int) * 1 * (106810926419491040757138675663699504100000000 : Int) = (119201886600105726550834054144961284781159041 : Int) * 26702731604872760189284668915924876025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G029082P00LogArgument / pow2z (2 : Int)) = N3.frac (119201886600105726550834054144961284781159041) (106810926419491040757138675663699504100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (106810926419491040757138675663699504100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106810926419491040757138675663699504099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (119201886600105726550834054144961284781159041 : Int) * 3 ≤ (4 : Int) * 106810926419491040757138675663699504100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69638045877646983376052540219914162056522877 rfl
  have hBridge42 : (q11EdgeS003G029082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (106810926419491040757138675663699504100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106810926419491040757138675663699504099999999 rfl
  have hInt45 : (2 : Int) * 106810926419491040757138675663699504100000000 ≤ (119201886600105726550834054144961284781159041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143983806961335098138224811107484846143477123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G029082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G029082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G029082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 119201886600105726550834054144961284781159041 : Int) - (Nat.log2 26702731604872760189284668915924876025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G029082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G029082P00LogDown_exact : rdn (q11EdgeS003G029082P00LogArgument / pow2z q11EdgeS003G029082P00LogK) = q11EdgeS003G029082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G029082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G029082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P00LogArgument = N3.frac (119201886600105726550834054144961284781159041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (106810926419491040757138675663699504100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119201886600105726550834054144961284781159041 : Int) * 1 * (106810926419491040757138675663699504100000000 : Int) = (119201886600105726550834054144961284781159041 : Int) * 26702731604872760189284668915924876025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P00LogArgument / pow2z q11EdgeS003G029082P00LogK) = N3.frac (119201886600105726550834054144961284781159041) (106810926419491040757138675663699504100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (106810926419491040757138675663699504100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1227064166215 : Int) * 106810926419491040757138675663699504100000000 ≤ (119201886600105726550834054144961284781159041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67920522285741520972958357456999124349122816 rfl
  have hInt18 : (119201886600105726550834054144961284781159041 : Int) * 1099511627776 < ((1227064166215 : Int)+1) * 106810926419491040757138675663699504100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38890404133749519784180318206700379750877183 rfl
  have hBridge19 : (rdn (q11EdgeS003G029082P00LogArgument / pow2z q11EdgeS003G029082P00LogK)) = N3.frac (1227064166215) 1099511627776 := root129_rdn_cert (1227064166215 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082P00LogDown = N3.frac (1227064166215) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1227064166215 : Int) * 1099511627776 = (1227064166215 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G029082P00LogArgument / pow2z q11EdgeS003G029082P00LogK)) = q11EdgeS003G029082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082P00LogUp_exact : rup (q11EdgeS003G029082P00LogArgument / pow2z q11EdgeS003G029082P00LogK) = q11EdgeS003G029082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G029082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G029082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P00LogArgument = N3.frac (119201886600105726550834054144961284781159041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (106810926419491040757138675663699504100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119201886600105726550834054144961284781159041 : Int) * 1 * (106810926419491040757138675663699504100000000 : Int) = (119201886600105726550834054144961284781159041 : Int) * 26702731604872760189284668915924876025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P00LogArgument / pow2z q11EdgeS003G029082P00LogK) = N3.frac (119201886600105726550834054144961284781159041) (106810926419491040757138675663699504100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (106810926419491040757138675663699504100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1227064166216 : Int)-1) * 106810926419491040757138675663699504100000000 < (119201886600105726550834054144961284781159041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67920522285741520972958357456999124349122815 rfl
  have hInt18 : (119201886600105726550834054144961284781159041 : Int) * 1099511627776 ≤ (1227064166216 : Int) * 106810926419491040757138675663699504100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38890404133749519784180318206700379750877184 rfl
  have hBridge19 : (rup (q11EdgeS003G029082P00LogArgument / pow2z q11EdgeS003G029082P00LogK)) = N3.frac (1227064166216) 1099511627776 := root129_rup_cert (1227064166216 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082P00LogUp = N3.frac (153383020777) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1227064166216 : Int) * 137438953472 = (153383020777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G029082P00LogArgument / pow2z q11EdgeS003G029082P00LogK)) = q11EdgeS003G029082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082P00LogY_exact : logCoordinate q11EdgeS003G029082P00LogDown = q11EdgeS003G029082P00LogY := by
  have hBridge1 : q11EdgeS003G029082P00LogDown = N3.frac (1227064166215) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1227064166215 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (127552538439 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G029082P00LogDown - (1 : Rat)) = N3.frac (127552538439) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1227064166215 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2326575793991 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G029082P00LogDown + (1 : Rat)) = N3.frac (2326575793991) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127552538439 : Int) * 1099511627776 * (2326575793991 : Int) = (127552538439 : Int) * 1099511627776 * (2326575793991 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G029082P00LogDown - (1 : Rat)) / (q11EdgeS003G029082P00LogDown + (1 : Rat))) = N3.frac (127552538439) (2326575793991) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G029082P00LogDown = ((q11EdgeS003G029082P00LogDown - (1 : Rat)) / (q11EdgeS003G029082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G029082P00LogDown = N3.frac (127552538439) (2326575793991) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G029082P00LogY = N3.frac (127552538439) (2326575793991) := rfl
  have hInt23 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127552538439 : Int) * 2326575793991 = (127552538439 : Int) * 2326575793991 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G029082P00LogDown = q11EdgeS003G029082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G029082P00LogH0 : Rat := ((1790888172665255553589193296675778596436206313752252280013581586743307503856969475780441386032768403608211452272981629518532172 : Rat) / 1789092448949196801070399661144637572140220528897399252556224864277512422511165978656413033595832924618896400739102693537894385)
def q11EdgeS003G029082P00LogH1 : Rat := ((331117825372392366404306483530563836628496407935076213800297908962223893774838146319302641139928191841 : Rat) / 991561433825222222396904846194377850865749005291222455183391674456732806511833629678873881619512322755)
def q11EdgeS003G029082P00LogH2 : Rat := ((12238481433563497144339961040459086671231036121194613179418454127694666902112 : Rat) / 61061006882567655443046989412001351623735900778468308044536993598413721744785)
def q11EdgeS003G029082P00LogH3 : Rat := ((323056205258785063750378026049558490025904906442711 : Rat) / 2256106238700386956647732484740271703045611814097197)
def q11EdgeS003G029082P00LogH4 : Rat := ((59688931027593465941799380 : Rat) / 535882537593300355099100019)
def q11EdgeS003G029082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082P00LogP1 : Rat := ((16269650062232572556721 : Rat) / 5412954925184852071708081)
def q11EdgeS003G029082P00LogP2 : Rat := ((264701513147504352067804722327543742762271841 : Rat) / 29300081022082947488931590710912619520072880702561)
def q11EdgeS003G029082P00LogP3 : Rat := ((4306600989853350304445861411981098706161382431440691242959793593361 : Rat) / 158600017876799105046875297174029484736976365658359241674122061294581095441)
def q11EdgeS003G029082P00LogP4 : Rat := ((70066891062578419354622711056234307829238334685513370858059675957583711025796403581529281 : Rat) / 858494747900625300776540992376084719364284853065993467691248202992842256720202276778245784951958721)
def q11EdgeS003G029082P00LogP5 : Rat := ((1139963798536721862328715038318534106541175404707221071658533740283891725887686558752257595842628448253294847601 : Rat) / 4646993373894017665117921197778279408156416958175062993652532115006525772756275269237436450898267336672458183737929074124401)
def q11EdgeS003G029082P00LogP6 : Rat := ((18546812085805856651908202449687316633633131990706834974290250213525501659545754316701871003101869604063095107547007830580820623276321 : Rat) / 25153965670520995700815086468363718695364840651165636071941702101738927284241956103409291268727955721604163404604832269025592029427269593219550984481)
theorem q11EdgeS003G029082P00LogH6_exact : hsum (q11EdgeS003G029082P00LogY ^ 2) 6 0 = q11EdgeS003G029082P00LogH6 := by
  have hBridge1 : q11EdgeS003G029082P00LogY = N3.frac (127552538439) (2326575793991) := rfl
  have hInt2 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (127552538439 : Int) * (127552538439 : Int) * (5412954925184852071708081 : Int) = (16269650062232572556721 : Int) * 2326575793991 * 2326575793991 := rfl
  have hBridge6 : (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) = N3.frac (16269650062232572556721) (5412954925184852071708081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P00LogY ^ 2) = (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) := pow_two q11EdgeS003G029082P00LogY
  have hBridge8 : (q11EdgeS003G029082P00LogY ^ 2) = N3.frac (16269650062232572556721) (5412954925184852071708081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G029082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G029082P00LogH5_exact : hsum (q11EdgeS003G029082P00LogY ^ 2) 5 1 = q11EdgeS003G029082P00LogH5 := by
  have hBridge1 : q11EdgeS003G029082P00LogY = N3.frac (127552538439) (2326575793991) := rfl
  have hInt2 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (127552538439 : Int) * (127552538439 : Int) * (5412954925184852071708081 : Int) = (16269650062232572556721 : Int) * 2326575793991 * 2326575793991 := rfl
  have hBridge6 : (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) = N3.frac (16269650062232572556721) (5412954925184852071708081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P00LogY ^ 2) = (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) := pow_two q11EdgeS003G029082P00LogY
  have hBridge8 : (q11EdgeS003G029082P00LogY ^ 2) = N3.frac (16269650062232572556721) (5412954925184852071708081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16269650062232572556721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5412954925184852071708081 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G029082P00LogY ^ 2) * q11EdgeS003G029082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082P00LogY ^ 2) * q11EdgeS003G029082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082P00LogY ^ 2) * q11EdgeS003G029082P00LogH6)) = q11EdgeS003G029082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P00LogY ^ 2) 5 0 q11EdgeS003G029082P00LogH6 q11EdgeS003G029082P00LogH5 q11EdgeS003G029082P00LogH6_exact hBridge32
theorem q11EdgeS003G029082P00LogH4_exact : hsum (q11EdgeS003G029082P00LogY ^ 2) 4 2 = q11EdgeS003G029082P00LogH4 := by
  have hBridge1 : q11EdgeS003G029082P00LogY = N3.frac (127552538439) (2326575793991) := rfl
  have hInt2 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (127552538439 : Int) * (127552538439 : Int) * (5412954925184852071708081 : Int) = (16269650062232572556721 : Int) * 2326575793991 * 2326575793991 := rfl
  have hBridge6 : (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) = N3.frac (16269650062232572556721) (5412954925184852071708081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P00LogY ^ 2) = (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) := pow_two q11EdgeS003G029082P00LogY
  have hBridge8 : (q11EdgeS003G029082P00LogY ^ 2) = N3.frac (16269650062232572556721) (5412954925184852071708081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P00LogH4 = N3.frac (59688931027593465941799380) (535882537593300355099100019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59542504177033372788788891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16269650062232572556721 : Int) * (1 : Int) * (59542504177033372788788891 : Int) = (16269650062232572556721 : Int) * 5412954925184852071708081 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G029082P00LogY ^ 2) * q11EdgeS003G029082P00LogH5) = N3.frac (16269650062232572556721) (59542504177033372788788891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59542504177033372788788891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (535882537593300355099100019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59542504177033372788788891 + (16269650062232572556721 : Int) * 9) * (535882537593300355099100019 : Int) = (59688931027593465941799380 : Int) * 9 * 59542504177033372788788891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082P00LogY ^ 2) * q11EdgeS003G029082P00LogH5)) = N3.frac (59688931027593465941799380) (535882537593300355099100019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (535882537593300355099100019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (535882537593300355099100019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59688931027593465941799380 : Int) * 535882537593300355099100019 = (59688931027593465941799380 : Int) * 535882537593300355099100019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082P00LogY ^ 2) * q11EdgeS003G029082P00LogH5)) = q11EdgeS003G029082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P00LogY ^ 2) 4 1 q11EdgeS003G029082P00LogH5 q11EdgeS003G029082P00LogH4 q11EdgeS003G029082P00LogH5_exact hBridge32
theorem q11EdgeS003G029082P00LogH3_exact : hsum (q11EdgeS003G029082P00LogY ^ 2) 3 3 = q11EdgeS003G029082P00LogH3 := by
  have hBridge1 : q11EdgeS003G029082P00LogY = N3.frac (127552538439) (2326575793991) := rfl
  have hInt2 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (127552538439 : Int) * (127552538439 : Int) * (5412954925184852071708081 : Int) = (16269650062232572556721 : Int) * 2326575793991 * 2326575793991 := rfl
  have hBridge6 : (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) = N3.frac (16269650062232572556721) (5412954925184852071708081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P00LogY ^ 2) = (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) := pow_two q11EdgeS003G029082P00LogY
  have hBridge8 : (q11EdgeS003G029082P00LogY ^ 2) = N3.frac (16269650062232572556721) (5412954925184852071708081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P00LogH3 = N3.frac (323056205258785063750378026049558490025904906442711) (2256106238700386956647732484740271703045611814097197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P00LogH4 = N3.frac (59688931027593465941799380) (535882537593300355099100019) := rfl
  have hInt19 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (535882537593300355099100019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (322300891242912422378247497820038814720801687728171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16269650062232572556721 : Int) * (59688931027593465941799380 : Int) * (322300891242912422378247497820038814720801687728171 : Int) = (107902002267520196018646889931382186443316959220 : Int) * 5412954925184852071708081 * 535882537593300355099100019 := rfl
  have hBridge23 : ((q11EdgeS003G029082P00LogY ^ 2) * q11EdgeS003G029082P00LogH4) = N3.frac (107902002267520196018646889931382186443316959220) (322300891242912422378247497820038814720801687728171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (322300891242912422378247497820038814720801687728171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2256106238700386956647732484740271703045611814097197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 322300891242912422378247497820038814720801687728171 + (107902002267520196018646889931382186443316959220 : Int) * 7) * (2256106238700386956647732484740271703045611814097197 : Int) = (323056205258785063750378026049558490025904906442711 : Int) * 7 * 322300891242912422378247497820038814720801687728171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082P00LogY ^ 2) * q11EdgeS003G029082P00LogH4)) = N3.frac (323056205258785063750378026049558490025904906442711) (2256106238700386956647732484740271703045611814097197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2256106238700386956647732484740271703045611814097197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2256106238700386956647732484740271703045611814097197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (323056205258785063750378026049558490025904906442711 : Int) * 2256106238700386956647732484740271703045611814097197 = (323056205258785063750378026049558490025904906442711 : Int) * 2256106238700386956647732484740271703045611814097197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082P00LogY ^ 2) * q11EdgeS003G029082P00LogH4)) = q11EdgeS003G029082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P00LogY ^ 2) 3 2 q11EdgeS003G029082P00LogH4 q11EdgeS003G029082P00LogH3 q11EdgeS003G029082P00LogH4_exact hBridge32
theorem q11EdgeS003G029082P00LogH2_exact : hsum (q11EdgeS003G029082P00LogY ^ 2) 2 4 = q11EdgeS003G029082P00LogH2 := by
  have hBridge1 : q11EdgeS003G029082P00LogY = N3.frac (127552538439) (2326575793991) := rfl
  have hInt2 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (127552538439 : Int) * (127552538439 : Int) * (5412954925184852071708081 : Int) = (16269650062232572556721 : Int) * 2326575793991 * 2326575793991 := rfl
  have hBridge6 : (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) = N3.frac (16269650062232572556721) (5412954925184852071708081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P00LogY ^ 2) = (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) := pow_two q11EdgeS003G029082P00LogY
  have hBridge8 : (q11EdgeS003G029082P00LogY ^ 2) = N3.frac (16269650062232572556721) (5412954925184852071708081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P00LogH2 = N3.frac (12238481433563497144339961040459086671231036121194613179418454127694666902112) (61061006882567655443046989412001351623735900778468308044536993598413721744785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P00LogH3 = N3.frac (323056205258785063750378026049558490025904906442711) (2256106238700386956647732484740271703045611814097197) := rfl
  have hInt19 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2256106238700386956647732484740271703045611814097197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12212201376513531088609397882400270324747180155693661608907398719682744348957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16269650062232572556721 : Int) * (323056205258785063750378026049558490025904906442711 : Int) * (12212201376513531088609397882400270324747180155693661608907398719682744348957 : Int) = (5256011409993211146112631611763269296771193100190314102211081602384510631 : Int) * 5412954925184852071708081 * 2256106238700386956647732484740271703045611814097197 := rfl
  have hBridge23 : ((q11EdgeS003G029082P00LogY ^ 2) * q11EdgeS003G029082P00LogH3) = N3.frac (5256011409993211146112631611763269296771193100190314102211081602384510631) (12212201376513531088609397882400270324747180155693661608907398719682744348957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12212201376513531088609397882400270324747180155693661608907398719682744348957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61061006882567655443046989412001351623735900778468308044536993598413721744785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12212201376513531088609397882400270324747180155693661608907398719682744348957 + (5256011409993211146112631611763269296771193100190314102211081602384510631 : Int) * 5) * (61061006882567655443046989412001351623735900778468308044536993598413721744785 : Int) = (12238481433563497144339961040459086671231036121194613179418454127694666902112 : Int) * 5 * 12212201376513531088609397882400270324747180155693661608907398719682744348957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082P00LogY ^ 2) * q11EdgeS003G029082P00LogH3)) = N3.frac (12238481433563497144339961040459086671231036121194613179418454127694666902112) (61061006882567655443046989412001351623735900778468308044536993598413721744785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61061006882567655443046989412001351623735900778468308044536993598413721744785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61061006882567655443046989412001351623735900778468308044536993598413721744785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12238481433563497144339961040459086671231036121194613179418454127694666902112 : Int) * 61061006882567655443046989412001351623735900778468308044536993598413721744785 = (12238481433563497144339961040459086671231036121194613179418454127694666902112 : Int) * 61061006882567655443046989412001351623735900778468308044536993598413721744785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082P00LogY ^ 2) * q11EdgeS003G029082P00LogH3)) = q11EdgeS003G029082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P00LogY ^ 2) 2 3 q11EdgeS003G029082P00LogH3 q11EdgeS003G029082P00LogH2 q11EdgeS003G029082P00LogH3_exact hBridge32
theorem q11EdgeS003G029082P00LogH1_exact : hsum (q11EdgeS003G029082P00LogY ^ 2) 1 5 = q11EdgeS003G029082P00LogH1 := by
  have hBridge1 : q11EdgeS003G029082P00LogY = N3.frac (127552538439) (2326575793991) := rfl
  have hInt2 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (127552538439 : Int) * (127552538439 : Int) * (5412954925184852071708081 : Int) = (16269650062232572556721 : Int) * 2326575793991 * 2326575793991 := rfl
  have hBridge6 : (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) = N3.frac (16269650062232572556721) (5412954925184852071708081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P00LogY ^ 2) = (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) := pow_two q11EdgeS003G029082P00LogY
  have hBridge8 : (q11EdgeS003G029082P00LogY ^ 2) = N3.frac (16269650062232572556721) (5412954925184852071708081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P00LogH1 = N3.frac (331117825372392366404306483530563836628496407935076213800297908962223893774838146319302641139928191841) (991561433825222222396904846194377850865749005291222455183391674456732806511833629678873881619512322755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P00LogH2 = N3.frac (12238481433563497144339961040459086671231036121194613179418454127694666902112) (61061006882567655443046989412001351623735900778468308044536993598413721744785) := rfl
  have hInt19 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61061006882567655443046989412001351623735900778468308044536993598413721744785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (330520477941740740798968282064792616955249668430407485061130558152244268837277876559624627206504107585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16269650062232572556721 : Int) * (12238481433563497144339961040459086671231036121194613179418454127694666902112 : Int) * (330520477941740740798968282064792616955249668430407485061130558152244268837277876559624627206504107585 : Int) = (199115810217208535112733821923739891082246501556242913055783603326541645853423253226004644474694752 : Int) * 5412954925184852071708081 * 61061006882567655443046989412001351623735900778468308044536993598413721744785 := rfl
  have hBridge23 : ((q11EdgeS003G029082P00LogY ^ 2) * q11EdgeS003G029082P00LogH2) = N3.frac (199115810217208535112733821923739891082246501556242913055783603326541645853423253226004644474694752) (330520477941740740798968282064792616955249668430407485061130558152244268837277876559624627206504107585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (330520477941740740798968282064792616955249668430407485061130558152244268837277876559624627206504107585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (991561433825222222396904846194377850865749005291222455183391674456732806511833629678873881619512322755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 330520477941740740798968282064792616955249668430407485061130558152244268837277876559624627206504107585 + (199115810217208535112733821923739891082246501556242913055783603326541645853423253226004644474694752 : Int) * 3) * (991561433825222222396904846194377850865749005291222455183391674456732806511833629678873881619512322755 : Int) = (331117825372392366404306483530563836628496407935076213800297908962223893774838146319302641139928191841 : Int) * 3 * 330520477941740740798968282064792616955249668430407485061130558152244268837277876559624627206504107585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082P00LogY ^ 2) * q11EdgeS003G029082P00LogH2)) = N3.frac (331117825372392366404306483530563836628496407935076213800297908962223893774838146319302641139928191841) (991561433825222222396904846194377850865749005291222455183391674456732806511833629678873881619512322755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (991561433825222222396904846194377850865749005291222455183391674456732806511833629678873881619512322755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (991561433825222222396904846194377850865749005291222455183391674456732806511833629678873881619512322755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (331117825372392366404306483530563836628496407935076213800297908962223893774838146319302641139928191841 : Int) * 991561433825222222396904846194377850865749005291222455183391674456732806511833629678873881619512322755 = (331117825372392366404306483530563836628496407935076213800297908962223893774838146319302641139928191841 : Int) * 991561433825222222396904846194377850865749005291222455183391674456732806511833629678873881619512322755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082P00LogY ^ 2) * q11EdgeS003G029082P00LogH2)) = q11EdgeS003G029082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P00LogY ^ 2) 1 4 q11EdgeS003G029082P00LogH2 q11EdgeS003G029082P00LogH1 q11EdgeS003G029082P00LogH2_exact hBridge32
theorem q11EdgeS003G029082P00LogH0_exact : hsum (q11EdgeS003G029082P00LogY ^ 2) 0 6 = q11EdgeS003G029082P00LogH0 := by
  have hBridge1 : q11EdgeS003G029082P00LogY = N3.frac (127552538439) (2326575793991) := rfl
  have hInt2 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (127552538439 : Int) * (127552538439 : Int) * (5412954925184852071708081 : Int) = (16269650062232572556721 : Int) * 2326575793991 * 2326575793991 := rfl
  have hBridge6 : (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) = N3.frac (16269650062232572556721) (5412954925184852071708081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P00LogY ^ 2) = (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) := pow_two q11EdgeS003G029082P00LogY
  have hBridge8 : (q11EdgeS003G029082P00LogY ^ 2) = N3.frac (16269650062232572556721) (5412954925184852071708081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P00LogH0 = N3.frac (1790888172665255553589193296675778596436206313752252280013581586743307503856969475780441386032768403608211452272981629518532172) (1789092448949196801070399661144637572140220528897399252556224864277512422511165978656413033595832924618896400739102693537894385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P00LogH1 = N3.frac (331117825372392366404306483530563836628496407935076213800297908962223893774838146319302641139928191841) (991561433825222222396904846194377850865749005291222455183391674456732806511833629678873881619512322755) := rfl
  have hInt19 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (991561433825222222396904846194377850865749005291222455183391674456732806511833629678873881619512322755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1789092448949196801070399661144637572140220528897399252556224864277512422511165978656413033595832924618896400739102693537894385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16269650062232572556721 : Int) * (331117825372392366404306483530563836628496407935076213800297908962223893774838146319302641139928191841 : Int) * (1789092448949196801070399661144637572140220528897399252556224864277512422511165978656413033595832924618896400739102693537894385 : Int) = (1795723716058752518793635531141024295985784854853027457356722465795081345803497124028352436935478989315051533878935980637787 : Int) * 5412954925184852071708081 * 991561433825222222396904846194377850865749005291222455183391674456732806511833629678873881619512322755 := rfl
  have hBridge23 : ((q11EdgeS003G029082P00LogY ^ 2) * q11EdgeS003G029082P00LogH1) = N3.frac (1795723716058752518793635531141024295985784854853027457356722465795081345803497124028352436935478989315051533878935980637787) (1789092448949196801070399661144637572140220528897399252556224864277512422511165978656413033595832924618896400739102693537894385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1789092448949196801070399661144637572140220528897399252556224864277512422511165978656413033595832924618896400739102693537894385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1789092448949196801070399661144637572140220528897399252556224864277512422511165978656413033595832924618896400739102693537894385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1789092448949196801070399661144637572140220528897399252556224864277512422511165978656413033595832924618896400739102693537894385 + (1795723716058752518793635531141024295985784854853027457356722465795081345803497124028352436935478989315051533878935980637787 : Int) * 1) * (1789092448949196801070399661144637572140220528897399252556224864277512422511165978656413033595832924618896400739102693537894385 : Int) = (1790888172665255553589193296675778596436206313752252280013581586743307503856969475780441386032768403608211452272981629518532172 : Int) * 1 * 1789092448949196801070399661144637572140220528897399252556224864277512422511165978656413033595832924618896400739102693537894385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082P00LogY ^ 2) * q11EdgeS003G029082P00LogH1)) = N3.frac (1790888172665255553589193296675778596436206313752252280013581586743307503856969475780441386032768403608211452272981629518532172) (1789092448949196801070399661144637572140220528897399252556224864277512422511165978656413033595832924618896400739102693537894385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1789092448949196801070399661144637572140220528897399252556224864277512422511165978656413033595832924618896400739102693537894385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1789092448949196801070399661144637572140220528897399252556224864277512422511165978656413033595832924618896400739102693537894385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1790888172665255553589193296675778596436206313752252280013581586743307503856969475780441386032768403608211452272981629518532172 : Int) * 1789092448949196801070399661144637572140220528897399252556224864277512422511165978656413033595832924618896400739102693537894385 = (1790888172665255553589193296675778596436206313752252280013581586743307503856969475780441386032768403608211452272981629518532172 : Int) * 1789092448949196801070399661144637572140220528897399252556224864277512422511165978656413033595832924618896400739102693537894385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082P00LogY ^ 2) * q11EdgeS003G029082P00LogH1)) = q11EdgeS003G029082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P00LogY ^ 2) 0 5 q11EdgeS003G029082P00LogH1 q11EdgeS003G029082P00LogH0 q11EdgeS003G029082P00LogH1_exact hBridge32
theorem q11EdgeS003G029082P00LogP0_exact : (q11EdgeS003G029082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G029082P00LogP0 := by
  have hBridge1 : q11EdgeS003G029082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G029082P00LogP1_exact : (q11EdgeS003G029082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G029082P00LogP1 := by
  have hBridge1 : q11EdgeS003G029082P00LogP1 = N3.frac (16269650062232572556721) (5412954925184852071708081) := rfl
  have hBridge2 : q11EdgeS003G029082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082P00LogY = N3.frac (127552538439) (2326575793991) := rfl
  have hInt4 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (127552538439 : Int) * (127552538439 : Int) * (5412954925184852071708081 : Int) = (16269650062232572556721 : Int) * 2326575793991 * 2326575793991 := rfl
  have hBridge8 : (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) = N3.frac (16269650062232572556721) (5412954925184852071708081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P00LogY ^ 2) = (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) := pow_two q11EdgeS003G029082P00LogY
  have hBridge10 : (q11EdgeS003G029082P00LogY ^ 2) = N3.frac (16269650062232572556721) (5412954925184852071708081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (16269650062232572556721 : Int) * (5412954925184852071708081 : Int) = (16269650062232572556721 : Int) * 1 * 5412954925184852071708081 := rfl
  have hBridge15 : (q11EdgeS003G029082P00LogP0 * (q11EdgeS003G029082P00LogY ^ 2)) = N3.frac (16269650062232572556721) (5412954925184852071708081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16269650062232572556721 : Int) * 5412954925184852071708081 = (16269650062232572556721 : Int) * 5412954925184852071708081 := rfl
  have hBridge19 : (q11EdgeS003G029082P00LogP0 * (q11EdgeS003G029082P00LogY ^ 2)) = q11EdgeS003G029082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P00LogY ^ 2) 0 q11EdgeS003G029082P00LogP0 q11EdgeS003G029082P00LogP1 q11EdgeS003G029082P00LogP0_exact hBridge19
theorem q11EdgeS003G029082P00LogP2_exact : (q11EdgeS003G029082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G029082P00LogP2 := by
  have hBridge1 : q11EdgeS003G029082P00LogP2 = N3.frac (264701513147504352067804722327543742762271841) (29300081022082947488931590710912619520072880702561) := rfl
  have hBridge2 : q11EdgeS003G029082P00LogP1 = N3.frac (16269650062232572556721) (5412954925184852071708081) := rfl
  have hBridge3 : q11EdgeS003G029082P00LogY = N3.frac (127552538439) (2326575793991) := rfl
  have hInt4 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (127552538439 : Int) * (127552538439 : Int) * (5412954925184852071708081 : Int) = (16269650062232572556721 : Int) * 2326575793991 * 2326575793991 := rfl
  have hBridge8 : (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) = N3.frac (16269650062232572556721) (5412954925184852071708081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P00LogY ^ 2) = (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) := pow_two q11EdgeS003G029082P00LogY
  have hBridge10 : (q11EdgeS003G029082P00LogY ^ 2) = N3.frac (16269650062232572556721) (5412954925184852071708081) := hBridge9.trans hBridge8
  have hInt11 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29300081022082947488931590710912619520072880702561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16269650062232572556721 : Int) * (16269650062232572556721 : Int) * (29300081022082947488931590710912619520072880702561 : Int) = (264701513147504352067804722327543742762271841 : Int) * 5412954925184852071708081 * 5412954925184852071708081 := rfl
  have hBridge15 : (q11EdgeS003G029082P00LogP1 * (q11EdgeS003G029082P00LogY ^ 2)) = N3.frac (264701513147504352067804722327543742762271841) (29300081022082947488931590710912619520072880702561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29300081022082947488931590710912619520072880702561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29300081022082947488931590710912619520072880702561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (264701513147504352067804722327543742762271841 : Int) * 29300081022082947488931590710912619520072880702561 = (264701513147504352067804722327543742762271841 : Int) * 29300081022082947488931590710912619520072880702561 := rfl
  have hBridge19 : (q11EdgeS003G029082P00LogP1 * (q11EdgeS003G029082P00LogY ^ 2)) = q11EdgeS003G029082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P00LogY ^ 2) 1 q11EdgeS003G029082P00LogP1 q11EdgeS003G029082P00LogP2 q11EdgeS003G029082P00LogP1_exact hBridge19
theorem q11EdgeS003G029082P00LogP3_exact : (q11EdgeS003G029082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G029082P00LogP3 := by
  have hBridge1 : q11EdgeS003G029082P00LogP3 = N3.frac (4306600989853350304445861411981098706161382431440691242959793593361) (158600017876799105046875297174029484736976365658359241674122061294581095441) := rfl
  have hBridge2 : q11EdgeS003G029082P00LogP2 = N3.frac (264701513147504352067804722327543742762271841) (29300081022082947488931590710912619520072880702561) := rfl
  have hBridge3 : q11EdgeS003G029082P00LogY = N3.frac (127552538439) (2326575793991) := rfl
  have hInt4 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (127552538439 : Int) * (127552538439 : Int) * (5412954925184852071708081 : Int) = (16269650062232572556721 : Int) * 2326575793991 * 2326575793991 := rfl
  have hBridge8 : (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) = N3.frac (16269650062232572556721) (5412954925184852071708081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P00LogY ^ 2) = (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) := pow_two q11EdgeS003G029082P00LogY
  have hBridge10 : (q11EdgeS003G029082P00LogY ^ 2) = N3.frac (16269650062232572556721) (5412954925184852071708081) := hBridge9.trans hBridge8
  have hInt11 : (29300081022082947488931590710912619520072880702561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (158600017876799105046875297174029484736976365658359241674122061294581095441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (264701513147504352067804722327543742762271841 : Int) * (16269650062232572556721 : Int) * (158600017876799105046875297174029484736976365658359241674122061294581095441 : Int) = (4306600989853350304445861411981098706161382431440691242959793593361 : Int) * 29300081022082947488931590710912619520072880702561 * 5412954925184852071708081 := rfl
  have hBridge15 : (q11EdgeS003G029082P00LogP2 * (q11EdgeS003G029082P00LogY ^ 2)) = N3.frac (4306600989853350304445861411981098706161382431440691242959793593361) (158600017876799105046875297174029484736976365658359241674122061294581095441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (158600017876799105046875297174029484736976365658359241674122061294581095441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (158600017876799105046875297174029484736976365658359241674122061294581095441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4306600989853350304445861411981098706161382431440691242959793593361 : Int) * 158600017876799105046875297174029484736976365658359241674122061294581095441 = (4306600989853350304445861411981098706161382431440691242959793593361 : Int) * 158600017876799105046875297174029484736976365658359241674122061294581095441 := rfl
  have hBridge19 : (q11EdgeS003G029082P00LogP2 * (q11EdgeS003G029082P00LogY ^ 2)) = q11EdgeS003G029082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P00LogY ^ 2) 2 q11EdgeS003G029082P00LogP2 q11EdgeS003G029082P00LogP3 q11EdgeS003G029082P00LogP2_exact hBridge19
theorem q11EdgeS003G029082P00LogP4_exact : (q11EdgeS003G029082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G029082P00LogP4 := by
  have hBridge1 : q11EdgeS003G029082P00LogP4 = N3.frac (70066891062578419354622711056234307829238334685513370858059675957583711025796403581529281) (858494747900625300776540992376084719364284853065993467691248202992842256720202276778245784951958721) := rfl
  have hBridge2 : q11EdgeS003G029082P00LogP3 = N3.frac (4306600989853350304445861411981098706161382431440691242959793593361) (158600017876799105046875297174029484736976365658359241674122061294581095441) := rfl
  have hBridge3 : q11EdgeS003G029082P00LogY = N3.frac (127552538439) (2326575793991) := rfl
  have hInt4 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (127552538439 : Int) * (127552538439 : Int) * (5412954925184852071708081 : Int) = (16269650062232572556721 : Int) * 2326575793991 * 2326575793991 := rfl
  have hBridge8 : (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) = N3.frac (16269650062232572556721) (5412954925184852071708081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P00LogY ^ 2) = (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) := pow_two q11EdgeS003G029082P00LogY
  have hBridge10 : (q11EdgeS003G029082P00LogY ^ 2) = N3.frac (16269650062232572556721) (5412954925184852071708081) := hBridge9.trans hBridge8
  have hInt11 : (158600017876799105046875297174029484736976365658359241674122061294581095441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (858494747900625300776540992376084719364284853065993467691248202992842256720202276778245784951958721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4306600989853350304445861411981098706161382431440691242959793593361 : Int) * (16269650062232572556721 : Int) * (858494747900625300776540992376084719364284853065993467691248202992842256720202276778245784951958721 : Int) = (70066891062578419354622711056234307829238334685513370858059675957583711025796403581529281 : Int) * 158600017876799105046875297174029484736976365658359241674122061294581095441 * 5412954925184852071708081 := rfl
  have hBridge15 : (q11EdgeS003G029082P00LogP3 * (q11EdgeS003G029082P00LogY ^ 2)) = N3.frac (70066891062578419354622711056234307829238334685513370858059675957583711025796403581529281) (858494747900625300776540992376084719364284853065993467691248202992842256720202276778245784951958721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (858494747900625300776540992376084719364284853065993467691248202992842256720202276778245784951958721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (858494747900625300776540992376084719364284853065993467691248202992842256720202276778245784951958721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70066891062578419354622711056234307829238334685513370858059675957583711025796403581529281 : Int) * 858494747900625300776540992376084719364284853065993467691248202992842256720202276778245784951958721 = (70066891062578419354622711056234307829238334685513370858059675957583711025796403581529281 : Int) * 858494747900625300776540992376084719364284853065993467691248202992842256720202276778245784951958721 := rfl
  have hBridge19 : (q11EdgeS003G029082P00LogP3 * (q11EdgeS003G029082P00LogY ^ 2)) = q11EdgeS003G029082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P00LogY ^ 2) 3 q11EdgeS003G029082P00LogP3 q11EdgeS003G029082P00LogP4 q11EdgeS003G029082P00LogP3_exact hBridge19
theorem q11EdgeS003G029082P00LogP5_exact : (q11EdgeS003G029082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G029082P00LogP5 := by
  have hBridge1 : q11EdgeS003G029082P00LogP5 = N3.frac (1139963798536721862328715038318534106541175404707221071658533740283891725887686558752257595842628448253294847601) (4646993373894017665117921197778279408156416958175062993652532115006525772756275269237436450898267336672458183737929074124401) := rfl
  have hBridge2 : q11EdgeS003G029082P00LogP4 = N3.frac (70066891062578419354622711056234307829238334685513370858059675957583711025796403581529281) (858494747900625300776540992376084719364284853065993467691248202992842256720202276778245784951958721) := rfl
  have hBridge3 : q11EdgeS003G029082P00LogY = N3.frac (127552538439) (2326575793991) := rfl
  have hInt4 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (127552538439 : Int) * (127552538439 : Int) * (5412954925184852071708081 : Int) = (16269650062232572556721 : Int) * 2326575793991 * 2326575793991 := rfl
  have hBridge8 : (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) = N3.frac (16269650062232572556721) (5412954925184852071708081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P00LogY ^ 2) = (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) := pow_two q11EdgeS003G029082P00LogY
  have hBridge10 : (q11EdgeS003G029082P00LogY ^ 2) = N3.frac (16269650062232572556721) (5412954925184852071708081) := hBridge9.trans hBridge8
  have hInt11 : (858494747900625300776540992376084719364284853065993467691248202992842256720202276778245784951958721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4646993373894017665117921197778279408156416958175062993652532115006525772756275269237436450898267336672458183737929074124401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70066891062578419354622711056234307829238334685513370858059675957583711025796403581529281 : Int) * (16269650062232572556721 : Int) * (4646993373894017665117921197778279408156416958175062993652532115006525772756275269237436450898267336672458183737929074124401 : Int) = (1139963798536721862328715038318534106541175404707221071658533740283891725887686558752257595842628448253294847601 : Int) * 858494747900625300776540992376084719364284853065993467691248202992842256720202276778245784951958721 * 5412954925184852071708081 := rfl
  have hBridge15 : (q11EdgeS003G029082P00LogP4 * (q11EdgeS003G029082P00LogY ^ 2)) = N3.frac (1139963798536721862328715038318534106541175404707221071658533740283891725887686558752257595842628448253294847601) (4646993373894017665117921197778279408156416958175062993652532115006525772756275269237436450898267336672458183737929074124401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4646993373894017665117921197778279408156416958175062993652532115006525772756275269237436450898267336672458183737929074124401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4646993373894017665117921197778279408156416958175062993652532115006525772756275269237436450898267336672458183737929074124401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1139963798536721862328715038318534106541175404707221071658533740283891725887686558752257595842628448253294847601 : Int) * 4646993373894017665117921197778279408156416958175062993652532115006525772756275269237436450898267336672458183737929074124401 = (1139963798536721862328715038318534106541175404707221071658533740283891725887686558752257595842628448253294847601 : Int) * 4646993373894017665117921197778279408156416958175062993652532115006525772756275269237436450898267336672458183737929074124401 := rfl
  have hBridge19 : (q11EdgeS003G029082P00LogP4 * (q11EdgeS003G029082P00LogY ^ 2)) = q11EdgeS003G029082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P00LogY ^ 2) 4 q11EdgeS003G029082P00LogP4 q11EdgeS003G029082P00LogP5 q11EdgeS003G029082P00LogP4_exact hBridge19
theorem q11EdgeS003G029082P00LogP6_exact : (q11EdgeS003G029082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G029082P00LogP6 := by
  have hBridge1 : q11EdgeS003G029082P00LogP6 = N3.frac (18546812085805856651908202449687316633633131990706834974290250213525501659545754316701871003101869604063095107547007830580820623276321) (25153965670520995700815086468363718695364840651165636071941702101738927284241956103409291268727955721604163404604832269025592029427269593219550984481) := rfl
  have hBridge2 : q11EdgeS003G029082P00LogP5 = N3.frac (1139963798536721862328715038318534106541175404707221071658533740283891725887686558752257595842628448253294847601) (4646993373894017665117921197778279408156416958175062993652532115006525772756275269237436450898267336672458183737929074124401) := rfl
  have hBridge3 : q11EdgeS003G029082P00LogY = N3.frac (127552538439) (2326575793991) := rfl
  have hInt4 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (127552538439 : Int) * (127552538439 : Int) * (5412954925184852071708081 : Int) = (16269650062232572556721 : Int) * 2326575793991 * 2326575793991 := rfl
  have hBridge8 : (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) = N3.frac (16269650062232572556721) (5412954925184852071708081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P00LogY ^ 2) = (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) := pow_two q11EdgeS003G029082P00LogY
  have hBridge10 : (q11EdgeS003G029082P00LogY ^ 2) = N3.frac (16269650062232572556721) (5412954925184852071708081) := hBridge9.trans hBridge8
  have hInt11 : (4646993373894017665117921197778279408156416958175062993652532115006525772756275269237436450898267336672458183737929074124401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25153965670520995700815086468363718695364840651165636071941702101738927284241956103409291268727955721604163404604832269025592029427269593219550984481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1139963798536721862328715038318534106541175404707221071658533740283891725887686558752257595842628448253294847601 : Int) * (16269650062232572556721 : Int) * (25153965670520995700815086468363718695364840651165636071941702101738927284241956103409291268727955721604163404604832269025592029427269593219550984481 : Int) = (18546812085805856651908202449687316633633131990706834974290250213525501659545754316701871003101869604063095107547007830580820623276321 : Int) * 4646993373894017665117921197778279408156416958175062993652532115006525772756275269237436450898267336672458183737929074124401 * 5412954925184852071708081 := rfl
  have hBridge15 : (q11EdgeS003G029082P00LogP5 * (q11EdgeS003G029082P00LogY ^ 2)) = N3.frac (18546812085805856651908202449687316633633131990706834974290250213525501659545754316701871003101869604063095107547007830580820623276321) (25153965670520995700815086468363718695364840651165636071941702101738927284241956103409291268727955721604163404604832269025592029427269593219550984481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25153965670520995700815086468363718695364840651165636071941702101738927284241956103409291268727955721604163404604832269025592029427269593219550984481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25153965670520995700815086468363718695364840651165636071941702101738927284241956103409291268727955721604163404604832269025592029427269593219550984481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18546812085805856651908202449687316633633131990706834974290250213525501659545754316701871003101869604063095107547007830580820623276321 : Int) * 25153965670520995700815086468363718695364840651165636071941702101738927284241956103409291268727955721604163404604832269025592029427269593219550984481 = (18546812085805856651908202449687316633633131990706834974290250213525501659545754316701871003101869604063095107547007830580820623276321 : Int) * 25153965670520995700815086468363718695364840651165636071941702101738927284241956103409291268727955721604163404604832269025592029427269593219550984481 := rfl
  have hBridge19 : (q11EdgeS003G029082P00LogP5 * (q11EdgeS003G029082P00LogY ^ 2)) = q11EdgeS003G029082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P00LogY ^ 2) 5 q11EdgeS003G029082P00LogP5 q11EdgeS003G029082P00LogP6 q11EdgeS003G029082P00LogP5_exact hBridge19
def q11EdgeS003G029082P00LogPositive : QI := ⟨((822463677523 : Rat) / 549755813888), ((205615919381 : Rat) / 137438953472)⟩
theorem q11EdgeS003G029082P00LogPositive_exact : logPos q11EdgeS003G029082P00LogArgument q11EdgeS003G029082P00LogK = q11EdgeS003G029082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G029082P00LogArgument q11EdgeS003G029082P00LogK q11EdgeS003G029082P00LogDown q11EdgeS003G029082P00LogUp q11EdgeS003G029082P00LogY q11EdgeS003G029082P00LogH0 q11EdgeS003G029082P00LogP6 q11EdgeS003G029082P00LogPositive
    q11EdgeS003G029082P00LogDown_exact q11EdgeS003G029082P00LogUp_exact q11EdgeS003G029082P00LogY_exact q11EdgeS003G029082P00LogH0_exact q11EdgeS003G029082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P00LogDown = N3.frac (1227064166215) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G029082P00LogUp = N3.frac (153383020777) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G029082P00LogY = N3.frac (127552538439) (2326575793991) := rfl
  have hBridge7 : q11EdgeS003G029082P00LogH0 = N3.frac (1790888172665255553589193296675778596436206313752252280013581586743307503856969475780441386032768403608211452272981629518532172) (1789092448949196801070399661144637572140220528897399252556224864277512422511165978656413033595832924618896400739102693537894385) := rfl
  have hBridge8 : q11EdgeS003G029082P00LogP6 = N3.frac (18546812085805856651908202449687316633633131990706834974290250213525501659545754316701871003101869604063095107547007830580820623276321) (25153965670520995700815086468363718695364840651165636071941702101738927284241956103409291268727955721604163404604832269025592029427269593219550984481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1227064166215 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1227064166214 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G029082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2326575793991 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2326575793990 rfl
  have hInt15 : (0 : Int) * 2326575793991 ≤ (127552538439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127552538439 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G029082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1789092448949196801070399661144637572140220528897399252556224864277512422511165978656413033595832924618896400739102693537894385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4162459184937280181072082370315282511294064118205304625790928799975989676970281848855730713022265944384188544631749968458813373627675640535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (127552538439 : Int) * (1790888172665255553589193296675778596436206313752252280013581586743307503856969475780441386032768403608211452272981629518532172 : Int) * (4162459184937280181072082370315282511294064118205304625790928799975989676970281848855730713022265944384188544631749968458813373627675640535 : Int) = (228432332483835478078943802389238380342182674246218653269257756785138343211713239817534429416331129514821057562089503220303431931888159508 : Int) * 2326575793991 * 1789092448949196801070399661144637572140220528897399252556224864277512422511165978656413033595832924618896400739102693537894385 := rfl
  have hBridge21 : (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogH0) = N3.frac (228432332483835478078943802389238380342182674246218653269257756785138343211713239817534429416331129514821057562089503220303431931888159508) (4162459184937280181072082370315282511294064118205304625790928799975989676970281848855730713022265944384188544631749968458813373627675640535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4162459184937280181072082370315282511294064118205304625790928799975989676970281848855730713022265944384188544631749968458813373627675640535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4162459184937280181072082370315282511294064118205304625790928799975989676970281848855730713022265944384188544631749968458813373627675640535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (228432332483835478078943802389238380342182674246218653269257756785138343211713239817534429416331129514821057562089503220303431931888159508 : Int) * (4162459184937280181072082370315282511294064118205304625790928799975989676970281848855730713022265944384188544631749968458813373627675640535 : Int) = (456864664967670956157887604778476760684365348492437306538515513570276686423426479635068858832662259029642115124179006440606863863776319016 : Int) * 1 * 4162459184937280181072082370315282511294064118205304625790928799975989676970281848855730713022265944384188544631749968458813373627675640535 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogH0)) = N3.frac (456864664967670956157887604778476760684365348492437306538515513570276686423426479635068858832662259029642115124179006440606863863776319016) (4162459184937280181072082370315282511294064118205304625790928799975989676970281848855730713022265944384188544631749968458813373627675640535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (25153965670520995700815086468363718695364840651165636071941702101738927284241956103409291268727955721604163404604832269025592029427269593219550984481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (58522607651914742275259757286004638926245824789410883203732315964417238208127842363844440335587327331569497825279793421903594891763590790831988421703388294053671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127552538439 : Int) * (18546812085805856651908202449687316633633131990706834974290250213525501659545754316701871003101869604063095107547007830580820623276321 : Int) * (58522607651914742275259757286004638926245824789410883203732315964417238208127842363844440335587327331569497825279793421903594891763590790831988421703388294053671 : Int) = (2365692961495661296883844835663135418442254148468594158838186717103639508135968118760365580826370710905023649286702555309594122246616872471002919 : Int) * 2326575793991 * 25153965670520995700815086468363718695364840651165636071941702101738927284241956103409291268727955721604163404604832269025592029427269593219550984481 := rfl
  have hBridge31 : (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogP6) = N3.frac (2365692961495661296883844835663135418442254148468594158838186717103639508135968118760365580826370710905023649286702555309594122246616872471002919) (58522607651914742275259757286004638926245824789410883203732315964417238208127842363844440335587327331569497825279793421903594891763590790831988421703388294053671) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2326575793991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (127552538439 : Int) * (127552538439 : Int) * (5412954925184852071708081 : Int) = (16269650062232572556721 : Int) * 2326575793991 * 2326575793991 := rfl
  have hBridge36 : (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) = N3.frac (16269650062232572556721) (5412954925184852071708081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G029082P00LogY ^ 2) = (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogY) := pow_two q11EdgeS003G029082P00LogY
  have hBridge38 : (q11EdgeS003G029082P00LogY ^ 2) = N3.frac (16269650062232572556721) (5412954925184852071708081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5412954925184852071708081 - (16269650062232572556721 : Int) * 1) * (5412954925184852071708081 : Int) = (5396685275122619499151360 : Int) * 1 * 5412954925184852071708081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G029082P00LogY ^ 2)) = N3.frac (5396685275122619499151360) (5412954925184852071708081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (58522607651914742275259757286004638926245824789410883203732315964417238208127842363844440335587327331569497825279793421903594891763590790831988421703388294053671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5412954925184852071708081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (58346706991298494577236436638767212954565090448762826092605120677122766024973944716112028919569399099076949839755965164856279678365448402561244192036859160821760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5396685275122619499151360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2365692961495661296883844835663135418442254148468594158838186717103639508135968118760365580826370710905023649286702555309594122246616872471002919 : Int) * 5412954925184852071708081 * (58346706991298494577236436638767212954565090448762826092605120677122766024973944716112028919569399099076949839755965164856279678365448402561244192036859160821760 : Int) = (2365692961495661296883844835663135418442254148468594158838186717103639508135968118760365580826370710905023649286702555309594122246616872471002919 : Int) * 58522607651914742275259757286004638926245824789410883203732315964417238208127842363844440335587327331569497825279793421903594891763590790831988421703388294053671 * (5396685275122619499151360 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogP6) / ((1 : Rat) - (q11EdgeS003G029082P00LogY ^ 2))) = N3.frac (2365692961495661296883844835663135418442254148468594158838186717103639508135968118760365580826370710905023649286702555309594122246616872471002919) (58346706991298494577236436638767212954565090448762826092605120677122766024973944716112028919569399099076949839755965164856279678365448402561244192036859160821760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58346706991298494577236436638767212954565090448762826092605120677122766024973944716112028919569399099076949839755965164856279678365448402561244192036859160821760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (29173353495649247288618218319383606477282545224381413046302560338561383012486972358056014459784699549538474919877982582428139839182724201280622096018429580410880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2365692961495661296883844835663135418442254148468594158838186717103639508135968118760365580826370710905023649286702555309594122246616872471002919 : Int) * (29173353495649247288618218319383606477282545224381413046302560338561383012486972358056014459784699549538474919877982582428139839182724201280622096018429580410880 : Int) = (2365692961495661296883844835663135418442254148468594158838186717103639508135968118760365580826370710905023649286702555309594122246616872471002919 : Int) * 1 * 58346706991298494577236436638767212954565090448762826092605120677122766024973944716112028919569399099076949839755965164856279678365448402561244192036859160821760 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogP6) / ((1 : Rat) - (q11EdgeS003G029082P00LogY ^ 2)))) = N3.frac (2365692961495661296883844835663135418442254148468594158838186717103639508135968118760365580826370710905023649286702555309594122246616872471002919) (29173353495649247288618218319383606477282545224381413046302560338561383012486972358056014459784699549538474919877982582428139839182724201280622096018429580410880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G029082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G029082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G029082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G029082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((153383020777 : Int) * 1099511627776 - (1227064166215 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G029082P00LogUp - q11EdgeS003G029082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1227064166215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1227064166215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1227064166215 : Int) = (1 : Int) * 1099511627776 * (1227064166215 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G029082P00LogUp - q11EdgeS003G029082P00LogDown) / q11EdgeS003G029082P00LogDown) = N3.frac (1) (1227064166215) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4162459184937280181072082370315282511294064118205304625790928799975989676970281848855730713022265944384188544631749968458813373627675640535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (29173353495649247288618218319383606477282545224381413046302560338561383012486972358056014459784699549538474919877982582428139839182724201280622096018429580410880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2246348219164992041223602810592537698750755982277368804565297146069226491961496871570313113403421865314462568830604658846966767617069763498607901393419077691637760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((456864664967670956157887604778476760684365348492437306538515513570276686423426479635068858832662259029642115124179006440606863863776319016 : Int) * 29173353495649247288618218319383606477282545224381413046302560338561383012486972358056014459784699549538474919877982582428139839182724201280622096018429580410880 - (2365692961495661296883844835663135418442254148468594158838186717103639508135968118760365580826370710905023649286702555309594122246616872471002919 : Int) * 4162459184937280181072082370315282511294064118205304625790928799975989676970281848855730713022265944384188544631749968458813373627675640535) * (2246348219164992041223602810592537698750755982277368804565297146069226491961496871570313113403421865314462568830604658846966767617069763498607901393419077691637760 : Int) = (246555481015485689495715195968426438967479463255263767918366217859075007308871066460385995543106633513013494841639894548649705661786439965766327090523547395801413 : Int) * 4162459184937280181072082370315282511294064118205304625790928799975989676970281848855730713022265944384188544631749968458813373627675640535 * 29173353495649247288618218319383606477282545224381413046302560338561383012486972358056014459784699549538474919877982582428139839182724201280622096018429580410880 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogP6) / ((1 : Rat) - (q11EdgeS003G029082P00LogY ^ 2))))) = N3.frac (246555481015485689495715195968426438967479463255263767918366217859075007308871066460385995543106633513013494841639894548649705661786439965766327090523547395801413) (2246348219164992041223602810592537698750755982277368804565297146069226491961496871570313113403421865314462568830604658846966767617069763498607901393419077691637760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G029082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2246348219164992041223602810592537698750755982277368804565297146069226491961496871570313113403421865314462568830604658846966767617069763498607901393419077691637760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (214228460232257084009514123019460458636355970599877243477372850996897362896108328969031630840627848178335434802113023647972752343852020597325124873487384576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((246555481015485689495715195968426438967479463255263767918366217859075007308871066460385995543106633513013494841639894548649705661786439965766327090523547395801413 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2246348219164992041223602810592537698750755982277368804565297146069226491961496871570313113403421865314462568830604658846966767617069763498607901393419077691637760) * (214228460232257084009514123019460458636355970599877243477372850996897362896108328969031630840627848178335434802113023647972752343852020597325124873487384576000000000000000000000 : Int) = (320497069392740474983808523842582235236599947061452720932494162593538025660537687622301394089903234864390937145500089141441250784997363960355115664469011641036872926924069907509 : Int) * 2246348219164992041223602810592537698750755982277368804565297146069226491961496871570313113403421865314462568830604658846966767617069763498607901393419077691637760 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogP6) / ((1 : Rat) - (q11EdgeS003G029082P00LogY ^ 2))))) + ((q11EdgeS003G029082P00LogK : Rat) * L2.lo)) = N3.frac (320497069392740474983808523842582235236599947061452720932494162593538025660537687622301394089903234864390937145500089141441250784997363960355115664469011641036872926924069907509) (214228460232257084009514123019460458636355970599877243477372850996897362896108328969031630840627848178335434802113023647972752343852020597325124873487384576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4162459184937280181072082370315282511294064118205304625790928799975989676970281848855730713022265944384188544631749968458813373627675640535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (29173353495649247288618218319383606477282545224381413046302560338561383012486972358056014459784699549538474919877982582428139839182724201280622096018429580410880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2246348219164992041223602810592537698750755982277368804565297146069226491961496871570313113403421865314462568830604658846966767617069763498607901393419077691637760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((456864664967670956157887604778476760684365348492437306538515513570276686423426479635068858832662259029642115124179006440606863863776319016 : Int) * 29173353495649247288618218319383606477282545224381413046302560338561383012486972358056014459784699549538474919877982582428139839182724201280622096018429580410880 + (2365692961495661296883844835663135418442254148468594158838186717103639508135968118760365580826370710905023649286702555309594122246616872471002919 : Int) * 4162459184937280181072082370315282511294064118205304625790928799975989676970281848855730713022265944384188544631749968458813373627675640535) * (2246348219164992041223602810592537698750755982277368804565297146069226491961496871570313113403421865314462568830604658846966767617069763498607901393419077691637760 : Int) = (246555481015486053812431266300266159079584155378118208025505082022575468389625500420870248482196922609312942102729373922291695813979957643261153069521907930250939 : Int) * 4162459184937280181072082370315282511294064118205304625790928799975989676970281848855730713022265944384188544631749968458813373627675640535 * 29173353495649247288618218319383606477282545224381413046302560338561383012486972358056014459784699549538474919877982582428139839182724201280622096018429580410880 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogP6) / ((1 : Rat) - (q11EdgeS003G029082P00LogY ^ 2))))) = N3.frac (246555481015486053812431266300266159079584155378118208025505082022575468389625500420870248482196922609312942102729373922291695813979957643261153069521907930250939) (2246348219164992041223602810592537698750755982277368804565297146069226491961496871570313113403421865314462568830604658846966767617069763498607901393419077691637760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2246348219164992041223602810592537698750755982277368804565297146069226491961496871570313113403421865314462568830604658846966767617069763498607901393419077691637760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1227064166215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2246348219164992041223602810592537698750755982277368804565297146069226491961496871570313113403421865314462568830604658846966767617069763498607901393419077691637760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((246555481015486053812431266300266159079584155378118208025505082022575468389625500420870248482196922609312942102729373922291695813979957643261153069521907930250939 : Int) * 1227064166215 + (1 : Int) * 2246348219164992041223602810592537698750755982277368804565297146069226491961496871570313113403421865314462568830604658846966767617069763498607901393419077691637760) * (2246348219164992041223602810592537698750755982277368804565297146069226491961496871570313113403421865314462568830604658846966767617069763498607901393419077691637760 : Int) = (246555481017316722722023886761208858804294278856647104642630853448519999060152107908647115288442071121017353602346105535341674947704592263441458554997100449251003 : Int) * 2246348219164992041223602810592537698750755982277368804565297146069226491961496871570313113403421865314462568830604658846966767617069763498607901393419077691637760 * 1227064166215 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogP6) / ((1 : Rat) - (q11EdgeS003G029082P00LogY ^ 2))))) + ((q11EdgeS003G029082P00LogUp - q11EdgeS003G029082P00LogDown) / q11EdgeS003G029082P00LogDown)) = N3.frac (246555481017316722722023886761208858804294278856647104642630853448519999060152107908647115288442071121017353602346105535341674947704592263441458554997100449251003) (2246348219164992041223602810592537698750755982277368804565297146069226491961496871570313113403421865314462568830604658846966767617069763498607901393419077691637760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G029082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2246348219164992041223602810592537698750755982277368804565297146069226491961496871570313113403421865314462568830604658846966767617069763498607901393419077691637760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214228460232257084009514123019460458636355970599877243477372850996897362896108328969031630840627848178335434802113023647972752343852020597325124873487384576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((246555481017316722722023886761208858804294278856647104642630853448519999060152107908647115288442071121017353602346105535341674947704592263441458554997100449251003 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2246348219164992041223602810592537698750755982277368804565297146069226491961496871570313113403421865314462568830604658846966767617069763498607901393419077691637760) * (214228460232257084009514123019460458636355970599877243477372850996897362896108328969031630840627848178335434802113023647972752343852020597325124873487384576000000000000000000000 : Int) = (320497069392915095920278687877531767165545681202093781964004148284036351901116495046884788400783746277120628172904211943920126367080051492338402045208957298809586187840478270411 : Int) * 2246348219164992041223602810592537698750755982277368804565297146069226491961496871570313113403421865314462568830604658846966767617069763498607901393419077691637760 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogP6) / ((1 : Rat) - (q11EdgeS003G029082P00LogY ^ 2))))) + ((q11EdgeS003G029082P00LogUp - q11EdgeS003G029082P00LogDown) / q11EdgeS003G029082P00LogDown)) + ((q11EdgeS003G029082P00LogK : Rat) * L2.hi)) = N3.frac (320497069392915095920278687877531767165545681202093781964004148284036351901116495046884788400783746277120628172904211943920126367080051492338402045208957298809586187840478270411) (214228460232257084009514123019460458636355970599877243477372850996897362896108328969031630840627848178335434802113023647972752343852020597325124873487384576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (214228460232257084009514123019460458636355970599877243477372850996897362896108328969031630840627848178335434802113023647972752343852020597325124873487384576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1644927355046 : Int) * 214228460232257084009514123019460458636355970599877243477372850996897362896108328969031630840627848178335434802113023647972752343852020597325124873487384576000000000000000000000 ≤ (320497069392740474983808523842582235236599947061452720932494162593538025660537687622301394089903234864390937145500089141441250784997363960355115664469011641036872926924069907509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25867436500030216077944437451437630667097010230645985744360951943158467271552332477723990074757831652751564249702236436588087538440474581809955498448981823149600760038355369984 rfl
  have hInt114 : (320497069392740474983808523842582235236599947061452720932494162593538025660537687622301394089903234864390937145500089141441250784997363960355115664469011641036872926924069907509 : Int) * 1099511627776 < ((1644927355046 : Int)+1) * 214228460232257084009514123019460458636355970599877243477372850996897362896108328969031630840627848178335434802113023647972752343852020597325124873487384576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188361023732226867931569685568022827969258960369231257733011899053738895624555996491307640765870016525583870552410787211384664805411546015515169375038402752850399239961644630015 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogP6) / ((1 : Rat) - (q11EdgeS003G029082P00LogY ^ 2))))) + ((q11EdgeS003G029082P00LogK : Rat) * L2.lo))) = N3.frac (1644927355046) 1099511627776 := root129_rdn_cert (1644927355046 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (214228460232257084009514123019460458636355970599877243477372850996897362896108328969031630840627848178335434802113023647972752343852020597325124873487384576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1644927355048 : Int)-1) * 214228460232257084009514123019460458636355970599877243477372850996897362896108328969031630840627848178335434802113023647972752343852020597325124873487384576000000000000000000000 < (320497069392915095920278687877531767165545681202093781964004148284036351901116495046884788400783746277120628172904211943920126367080051492338402045208957298809586187840478270411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3636726369852673793522319636386488578330570530074736025270122328560240187966240924181250479897932501065015774536631898530603714311724097834176148420581393450761321955706535935 rfl
  have hInt118 : (320497069392915095920278687877531767165545681202093781964004148284036351901116495046884788400783746277120628172904211943920126367080051492338402045208957298809586187840478270411 : Int) * 1099511627776 ≤ (1644927355048 : Int) * 214228460232257084009514123019460458636355970599877243477372850996897362896108328969031630840627848178335434802113023647972752343852020597325124873487384576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210591733862404410215991803383073970058025400069802507452102728668337122708142088044850380360729915677270419027576391749442148629540296499490948725066803182549238678044293464064 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogP6) / ((1 : Rat) - (q11EdgeS003G029082P00LogY ^ 2))))) + ((q11EdgeS003G029082P00LogUp - q11EdgeS003G029082P00LogDown) / q11EdgeS003G029082P00LogDown)) + ((q11EdgeS003G029082P00LogK : Rat) * L2.hi))) = N3.frac (1644927355048) 1099511627776 := root129_rup_cert (1644927355048 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G029082P00LogPositive.lo = N3.frac (822463677523) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G029082P00LogPositive.hi = N3.frac (205615919381) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1644927355046 : Int) * 549755813888 = (822463677523 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogP6) / ((1 : Rat) - (q11EdgeS003G029082P00LogY ^ 2))))) + ((q11EdgeS003G029082P00LogK : Rat) * L2.lo))) = q11EdgeS003G029082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1644927355048 : Int) * 137438953472 = (205615919381 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P00LogY * q11EdgeS003G029082P00LogP6) / ((1 : Rat) - (q11EdgeS003G029082P00LogY ^ 2))))) + ((q11EdgeS003G029082P00LogUp - q11EdgeS003G029082P00LogDown) / q11EdgeS003G029082P00LogDown)) + ((q11EdgeS003G029082P00LogK : Rat) * L2.hi))) = q11EdgeS003G029082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G029082P00LogValue : QI := ⟨((822463677523 : Rat) / 549755813888), ((205615919381 : Rat) / 137438953472)⟩
theorem q11EdgeS003G029082P00LogValue_exact : logI q11EdgeS003G029082P00LogArgument = q11EdgeS003G029082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G029082P00LogArgument q11EdgeS003G029082P00LogK q11EdgeS003G029082P00LogPositive q11EdgeS003G029082P00LogValue q11EdgeS003G029082P00LogK_exact q11EdgeS003G029082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P00LogArgument = N3.frac (119201886600105726550834054144961284781159041) (26702731604872760189284668915924876025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26702731604872760189284668915924876025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26702731604872760189284668915924876024999999 rfl
  have hInt7 : (0 : Int) * 26702731604872760189284668915924876025000000 < (119201886600105726550834054144961284781159041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119201886600105726550834054144961284781159040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G029082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082P00LogPositive.lo = N3.frac (822463677523) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G029082P00LogPositive.hi = N3.frac (205615919381) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G029082P00LogValue.lo = N3.frac (822463677523) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G029082P00LogValue.hi = N3.frac (205615919381) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (822463677523 : Int) * 549755813888 = (822463677523 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G029082P00LogPositive.lo = q11EdgeS003G029082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (205615919381 : Int) * 137438953472 = (205615919381 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G029082P00LogPositive.hi = q11EdgeS003G029082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G029082P00AtanMagnitude : Rat := ((10714979071202207231679 : Rat) / 2095497579050000000000)
def q11EdgeS003G029082P00AtanReduced : Rat := ((2095497579050000000000 : Rat) / 10714979071202207231679)
def q11EdgeS003G029082P00AtanRatio : Rat := ((-137234632647188660687 : Rat) / 2644436109638754642748)
def q11EdgeS003G029082P00AtanDown : Rat := ((-57059829799 : Rat) / 1099511627776)
def q11EdgeS003G029082P00AtanUp : Rat := ((-28529914899 : Rat) / 549755813888)
def q11EdgeS003G029082P00AtanIndex : Nat := 1
theorem q11EdgeS003G029082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G029082P00AtanArgument = q11EdgeS003G029082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G029082P00AtanArgument = N3.frac (10714979071202207231679) (2095497579050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (0 : Int) * 2095497579050000000000 ≤ (10714979071202207231679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10714979071202207231679 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G029082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G029082P00AtanMagnitude = N3.frac (10714979071202207231679) (2095497579050000000000) := rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10714979071202207231679 : Int) * 2095497579050000000000 = (10714979071202207231679 : Int) * 2095497579050000000000 := rfl
  have hBridge11 : q11EdgeS003G029082P00AtanArgument = q11EdgeS003G029082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G029082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G029082P00AtanMagnitude = q11EdgeS003G029082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G029082P00AtanMagnitude = N3.frac (10714979071202207231679) (2095497579050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (1 : Int) * 2095497579050000000000 < (10714979071202207231679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8619481492152207231678 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G029082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10714979071202207231679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10714979071202207231679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2095497579050000000000 * (10714979071202207231679 : Int) = (2095497579050000000000 : Int) * 1 * (10714979071202207231679 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G029082P00AtanMagnitude) = N3.frac (2095497579050000000000) (10714979071202207231679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G029082P00AtanReduced = N3.frac (2095497579050000000000) (10714979071202207231679) := rfl
  have hInt14 : (10714979071202207231679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10714979071202207231679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2095497579050000000000 : Int) * 10714979071202207231679 = (2095497579050000000000 : Int) * 10714979071202207231679 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G029082P00AtanMagnitude) = q11EdgeS003G029082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G029082P00AtanIndex_exact : atIdx q11EdgeS003G029082P00AtanReduced = q11EdgeS003G029082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G029082P00AtanReduced = N3.frac (2095497579050000000000) (10714979071202207231679) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10714979071202207231679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10714979071202207231678 rfl
  have hInt12 : (1 : Int) * 10714979071202207231679 ≤ (2095497579050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6049001561197792768321 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G029082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (10714979071202207231679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10714979071202207231678 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2095497579050000000000 : Int) * 8 < (3 : Int) * 10714979071202207231679 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15380956581206621695036 rfl
  have hBridge25 : q11EdgeS003G029082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G029082P00AtanIndex]
theorem q11EdgeS003G029082P00AtanRatio_exact : (q11EdgeS003G029082P00AtanReduced - (q11EdgeS003G029082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G029082P00AtanReduced * ((q11EdgeS003G029082P00AtanIndex : Rat) / 4)) = q11EdgeS003G029082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G029082P00AtanReduced = N3.frac (2095497579050000000000) (10714979071202207231679) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G029082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G029082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G029082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G029082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10714979071202207231679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42859916284808828926716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2095497579050000000000 : Int) * 4 - (1 : Int) * 10714979071202207231679) * (42859916284808828926716 : Int) = (-2332988755002207231679 : Int) * 10714979071202207231679 * 4 := rfl
  have hBridge16 : (q11EdgeS003G029082P00AtanReduced - ((q11EdgeS003G029082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2332988755002207231679) (42859916284808828926716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10714979071202207231679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10714979071202207231679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2095497579050000000000 : Int) * (1 : Int) * (10714979071202207231679 : Int) = (523874394762500000000 : Int) * 10714979071202207231679 * 4 := rfl
  have hBridge22 : (q11EdgeS003G029082P00AtanReduced * ((q11EdgeS003G029082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (523874394762500000000) (10714979071202207231679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10714979071202207231679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10714979071202207231679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10714979071202207231679 + (523874394762500000000 : Int) * 1) * (10714979071202207231679 : Int) = (11238853465964707231679 : Int) * 1 * 10714979071202207231679 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G029082P00AtanReduced * ((q11EdgeS003G029082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11238853465964707231679) (10714979071202207231679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (42859916284808828926716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10714979071202207231679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2644436109638754642748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11238853465964707231679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2332988755002207231679 : Int) * 10714979071202207231679 * (2644436109638754642748 : Int) = (-137234632647188660687 : Int) * 42859916284808828926716 * (11238853465964707231679 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082P00AtanReduced - ((q11EdgeS003G029082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082P00AtanReduced * ((q11EdgeS003G029082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-137234632647188660687) (2644436109638754642748) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G029082P00AtanRatio = N3.frac (-137234632647188660687) (2644436109638754642748) := rfl
  have hInt35 : (2644436109638754642748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2644436109638754642748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-137234632647188660687 : Int) * 2644436109638754642748 = (-137234632647188660687 : Int) * 2644436109638754642748 := rfl
  have hBridge38 : ((q11EdgeS003G029082P00AtanReduced - ((q11EdgeS003G029082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082P00AtanReduced * ((q11EdgeS003G029082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G029082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G029082P00AtanDown_exact : rdn q11EdgeS003G029082P00AtanRatio = q11EdgeS003G029082P00AtanDown := by
  have hBridge1 : q11EdgeS003G029082P00AtanRatio = N3.frac (-137234632647188660687) (2644436109638754642748) := rfl
  have hInt2 : 0 < (2644436109638754642748 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-57059829799 : Int) * 2644436109638754642748 ≤ (-137234632647188660687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1165247067389221205540 rfl
  have hInt4 : (-137234632647188660687 : Int) * 1099511627776 < ((-57059829799 : Int)+1) * 2644436109638754642748 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1479189042249533437207 rfl
  have hBridge5 : (rdn q11EdgeS003G029082P00AtanRatio) = N3.frac (-57059829799) 1099511627776 := root129_rdn_cert (-57059829799 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082P00AtanDown = N3.frac (-57059829799) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57059829799 : Int) * 1099511627776 = (-57059829799 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G029082P00AtanRatio) = q11EdgeS003G029082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G029082P00AtanUp_exact : rup q11EdgeS003G029082P00AtanRatio = q11EdgeS003G029082P00AtanUp := by
  have hBridge1 : q11EdgeS003G029082P00AtanRatio = N3.frac (-137234632647188660687) (2644436109638754642748) := rfl
  have hInt2 : 0 < (2644436109638754642748 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-57059829798 : Int)-1) * 2644436109638754642748 < (-137234632647188660687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1165247067389221205539 rfl
  have hInt4 : (-137234632647188660687 : Int) * 1099511627776 ≤ (-57059829798 : Int) * 2644436109638754642748 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1479189042249533437208 rfl
  have hBridge5 : (rup q11EdgeS003G029082P00AtanRatio) = N3.frac (-57059829798) 1099511627776 := root129_rup_cert (-57059829798 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082P00AtanUp = N3.frac (-28529914899) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57059829798 : Int) * 549755813888 = (-28529914899 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G029082P00AtanRatio) = q11EdgeS003G029082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G029082P00AtanH0 : Rat := ((1277068064582915858589955176756017724339921812191288608331046992055414899311352325275234098027388446095554247647132317316579 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G029082P00AtanH1 : Rat := ((351869452381879742032545486550259500274668995125126139551347159219508140067197717322648337003068141 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G029082P00AtanH2 : Rat := ((174582076372484009076330631941638433769153667528333192397262873697444927299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G029082P00AtanH3 : Rat := ((144386254077224581552689778825414785336801571408735 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G029082P00AtanH4 : Rat := ((13268881598170703286344327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G029082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082P00AtanP1 : Rat := ((3255824176690848380401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G029082P00AtanP2 : Rat := ((10600391069524640694197312233854684800920801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G029082P00AtanP3 : Rat := ((34513009526536085001879354297752317921183503312987462484321621201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G029082P00AtanP4 : Rat := ((112368290826857755819681545313123118105629160169293945574243961511842295237897474481601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G029082P00AtanP5 : Rat := ((365851397967511963236987097571538265771970739924148425395126234083931137845386697873371548227878277923502001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G029082P00AtanP6 : Rat := ((1191147826578770558229503152691349564905726609352413129272343874775655549012028791484629350326244299527128463420196486764932682401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G029082P00AtanH6_exact : hsum (-q11EdgeS003G029082P00AtanDown ^ 2) 6 0 = q11EdgeS003G029082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G029082P00AtanDown = N3.frac (-57059829799) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57059829799 : Int) * (-57059829799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3255824176690848380401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P00AtanDown ^ 2) = (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) := pow_two q11EdgeS003G029082P00AtanDown
  have hBridge8 : (q11EdgeS003G029082P00AtanDown ^ 2) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P00AtanDown ^ 2)) = N3.frac (-3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G029082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G029082P00AtanH5_exact : hsum (-q11EdgeS003G029082P00AtanDown ^ 2) 5 1 = q11EdgeS003G029082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G029082P00AtanDown = N3.frac (-57059829799) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57059829799 : Int) * (-57059829799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3255824176690848380401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P00AtanDown ^ 2) = (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) := pow_two q11EdgeS003G029082P00AtanDown
  have hBridge8 : (q11EdgeS003G029082P00AtanDown ^ 2) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P00AtanDown ^ 2)) = N3.frac (-3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3255824176690848380401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P00AtanDown ^ 2)) * q11EdgeS003G029082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082P00AtanDown ^ 2)) * q11EdgeS003G029082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082P00AtanDown ^ 2)) * q11EdgeS003G029082P00AtanH6)) = q11EdgeS003G029082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P00AtanDown ^ 2) 5 0 q11EdgeS003G029082P00AtanH6 q11EdgeS003G029082P00AtanH5 q11EdgeS003G029082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bbd6acdae168922a : q11EdgeS003G029082P00AtanH4 = N3.frac (13268881598170703286344327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G029082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P00AtanH4_exact : hsum (-q11EdgeS003G029082P00AtanDown ^ 2) 4 2 = q11EdgeS003G029082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G029082P00AtanDown = N3.frac (-57059829799) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57059829799 : Int) * (-57059829799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3255824176690848380401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P00AtanDown ^ 2) = (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) := pow_two q11EdgeS003G029082P00AtanDown
  have hBridge8 : (q11EdgeS003G029082P00AtanDown ^ 2) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P00AtanDown ^ 2)) = N3.frac (-3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P00AtanH4 = N3.frac (13268881598170703286344327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bbd6acdae168922a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3255824176690848380401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3255824176690848380401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P00AtanDown ^ 2)) * q11EdgeS003G029082P00AtanH5) = N3.frac (-3255824176690848380401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3255824176690848380401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13268881598170703286344327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082P00AtanDown ^ 2)) * q11EdgeS003G029082P00AtanH5)) = N3.frac (13268881598170703286344327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13268881598170703286344327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13268881598170703286344327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082P00AtanDown ^ 2)) * q11EdgeS003G029082P00AtanH5)) = q11EdgeS003G029082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P00AtanDown ^ 2) 4 1 q11EdgeS003G029082P00AtanH5 q11EdgeS003G029082P00AtanH4 q11EdgeS003G029082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d5eef51de3637b60 : q11EdgeS003G029082P00AtanH3 = N3.frac (144386254077224581552689778825414785336801571408735) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G029082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P00AtanH3_exact : hsum (-q11EdgeS003G029082P00AtanDown ^ 2) 3 3 = q11EdgeS003G029082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G029082P00AtanDown = N3.frac (-57059829799) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57059829799 : Int) * (-57059829799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3255824176690848380401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P00AtanDown ^ 2) = (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) := pow_two q11EdgeS003G029082P00AtanDown
  have hBridge8 : (q11EdgeS003G029082P00AtanDown ^ 2) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P00AtanDown ^ 2)) = N3.frac (-3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P00AtanH3 = N3.frac (144386254077224581552689778825414785336801571408735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d5eef51de3637b60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P00AtanH4 = N3.frac (13268881598170703286344327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bbd6acdae168922a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3255824176690848380401 : Int) * (13268881598170703286344327 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-43201145504972478496431373356747658447964335127 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P00AtanDown ^ 2)) * q11EdgeS003G029082P00AtanH4) = N3.frac (-43201145504972478496431373356747658447964335127) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-43201145504972478496431373356747658447964335127 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144386254077224581552689778825414785336801571408735 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082P00AtanDown ^ 2)) * q11EdgeS003G029082P00AtanH4)) = N3.frac (144386254077224581552689778825414785336801571408735) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144386254077224581552689778825414785336801571408735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144386254077224581552689778825414785336801571408735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082P00AtanDown ^ 2)) * q11EdgeS003G029082P00AtanH4)) = q11EdgeS003G029082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P00AtanDown ^ 2) 3 2 q11EdgeS003G029082P00AtanH4 q11EdgeS003G029082P00AtanH3 q11EdgeS003G029082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1c8ca04aeb53236f : q11EdgeS003G029082P00AtanH2 = N3.frac (174582076372484009076330631941638433769153667528333192397262873697444927299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G029082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P00AtanH2_exact : hsum (-q11EdgeS003G029082P00AtanDown ^ 2) 2 4 = q11EdgeS003G029082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G029082P00AtanDown = N3.frac (-57059829799) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57059829799 : Int) * (-57059829799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3255824176690848380401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P00AtanDown ^ 2) = (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) := pow_two q11EdgeS003G029082P00AtanDown
  have hBridge8 : (q11EdgeS003G029082P00AtanDown ^ 2) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P00AtanDown ^ 2)) = N3.frac (-3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P00AtanH2 = N3.frac (174582076372484009076330631941638433769153667528333192397262873697444927299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c8ca04aeb53236f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P00AtanH3 = N3.frac (144386254077224581552689778825414785336801571408735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d5eef51de3637b60
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3255824176690848380401 : Int) * (144386254077224581552689778825414785336801571408735 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-67156608115207910483164126382099859553447652470616891355228046104886105 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P00AtanDown ^ 2)) * q11EdgeS003G029082P00AtanH3) = N3.frac (-67156608115207910483164126382099859553447652470616891355228046104886105) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-67156608115207910483164126382099859553447652470616891355228046104886105 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174582076372484009076330631941638433769153667528333192397262873697444927299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082P00AtanDown ^ 2)) * q11EdgeS003G029082P00AtanH3)) = N3.frac (174582076372484009076330631941638433769153667528333192397262873697444927299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174582076372484009076330631941638433769153667528333192397262873697444927299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174582076372484009076330631941638433769153667528333192397262873697444927299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082P00AtanDown ^ 2)) * q11EdgeS003G029082P00AtanH3)) = q11EdgeS003G029082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P00AtanDown ^ 2) 2 3 q11EdgeS003G029082P00AtanH3 q11EdgeS003G029082P00AtanH2 q11EdgeS003G029082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2e5284ec82e80680 : q11EdgeS003G029082P00AtanH1 = N3.frac (351869452381879742032545486550259500274668995125126139551347159219508140067197717322648337003068141) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G029082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P00AtanH1_exact : hsum (-q11EdgeS003G029082P00AtanDown ^ 2) 1 5 = q11EdgeS003G029082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G029082P00AtanDown = N3.frac (-57059829799) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57059829799 : Int) * (-57059829799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3255824176690848380401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P00AtanDown ^ 2) = (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) := pow_two q11EdgeS003G029082P00AtanDown
  have hBridge8 : (q11EdgeS003G029082P00AtanDown ^ 2) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P00AtanDown ^ 2)) = N3.frac (-3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P00AtanH1 = N3.frac (351869452381879742032545486550259500274668995125126139551347159219508140067197717322648337003068141) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e5284ec82e80680
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P00AtanH2 = N3.frac (174582076372484009076330631941638433769153667528333192397262873697444927299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c8ca04aeb53236f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3255824176690848380401 : Int) * (174582076372484009076330631941638433769153667528333192397262873697444927299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-568408545070421562633094967716598634777251063721567489914706071158114686607973431140407341466899 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P00AtanDown ^ 2)) * q11EdgeS003G029082P00AtanH2) = N3.frac (-568408545070421562633094967716598634777251063721567489914706071158114686607973431140407341466899) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-568408545070421562633094967716598634777251063721567489914706071158114686607973431140407341466899 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351869452381879742032545486550259500274668995125126139551347159219508140067197717322648337003068141 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082P00AtanDown ^ 2)) * q11EdgeS003G029082P00AtanH2)) = N3.frac (351869452381879742032545486550259500274668995125126139551347159219508140067197717322648337003068141) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351869452381879742032545486550259500274668995125126139551347159219508140067197717322648337003068141 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351869452381879742032545486550259500274668995125126139551347159219508140067197717322648337003068141 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082P00AtanDown ^ 2)) * q11EdgeS003G029082P00AtanH2)) = q11EdgeS003G029082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P00AtanDown ^ 2) 1 4 q11EdgeS003G029082P00AtanH2 q11EdgeS003G029082P00AtanH1 q11EdgeS003G029082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_04973c85bffde70f : q11EdgeS003G029082P00AtanH0 = N3.frac (1277068064582915858589955176756017724339921812191288608331046992055414899311352325275234098027388446095554247647132317316579) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G029082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P00AtanH0_exact : hsum (-q11EdgeS003G029082P00AtanDown ^ 2) 0 6 = q11EdgeS003G029082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G029082P00AtanDown = N3.frac (-57059829799) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57059829799 : Int) * (-57059829799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3255824176690848380401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P00AtanDown ^ 2) = (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) := pow_two q11EdgeS003G029082P00AtanDown
  have hBridge8 : (q11EdgeS003G029082P00AtanDown ^ 2) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P00AtanDown ^ 2)) = N3.frac (-3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P00AtanH0 = N3.frac (1277068064582915858589955176756017724339921812191288608331046992055414899311352325275234098027388446095554247647132317316579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_04973c85bffde70f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P00AtanH1 = N3.frac (351869452381879742032545486550259500274668995125126139551347159219508140067197717322648337003068141) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e5284ec82e80680
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3255824176690848380401 : Int) * (351869452381879742032545486550259500274668995125126139551347159219508140067197717322648337003068141 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1145625070103893289724813385473153453282555259177030520129389432205673586984066066440351846279780465217822479377691904541 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P00AtanDown ^ 2)) * q11EdgeS003G029082P00AtanH1) = N3.frac (-1145625070103893289724813385473153453282555259177030520129389432205673586984066066440351846279780465217822479377691904541) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1145625070103893289724813385473153453282555259177030520129389432205673586984066066440351846279780465217822479377691904541 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277068064582915858589955176756017724339921812191288608331046992055414899311352325275234098027388446095554247647132317316579 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082P00AtanDown ^ 2)) * q11EdgeS003G029082P00AtanH1)) = N3.frac (1277068064582915858589955176756017724339921812191288608331046992055414899311352325275234098027388446095554247647132317316579) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277068064582915858589955176756017724339921812191288608331046992055414899311352325275234098027388446095554247647132317316579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277068064582915858589955176756017724339921812191288608331046992055414899311352325275234098027388446095554247647132317316579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082P00AtanDown ^ 2)) * q11EdgeS003G029082P00AtanH1)) = q11EdgeS003G029082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P00AtanDown ^ 2) 0 5 q11EdgeS003G029082P00AtanH1 q11EdgeS003G029082P00AtanH0 q11EdgeS003G029082P00AtanH1_exact hBridge33
theorem q11EdgeS003G029082P00AtanP0_exact : (q11EdgeS003G029082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G029082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G029082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a59761bea29fe5d1 : q11EdgeS003G029082P00AtanP1 = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G029082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P00AtanP1_exact : (q11EdgeS003G029082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G029082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G029082P00AtanP1 = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a59761bea29fe5d1
  have hBridge2 : q11EdgeS003G029082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082P00AtanDown = N3.frac (-57059829799) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57059829799 : Int) * (-57059829799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3255824176690848380401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P00AtanDown ^ 2) = (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) := pow_two q11EdgeS003G029082P00AtanDown
  have hBridge10 : (q11EdgeS003G029082P00AtanDown ^ 2) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3255824176690848380401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3255824176690848380401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P00AtanP0 * (q11EdgeS003G029082P00AtanDown ^ 2)) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3255824176690848380401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3255824176690848380401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P00AtanP0 * (q11EdgeS003G029082P00AtanDown ^ 2)) = q11EdgeS003G029082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P00AtanDown ^ 2) 0 q11EdgeS003G029082P00AtanP0 q11EdgeS003G029082P00AtanP1 q11EdgeS003G029082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4b27b9447cfbc57d : q11EdgeS003G029082P00AtanP2 = N3.frac (10600391069524640694197312233854684800920801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G029082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P00AtanP2_exact : (q11EdgeS003G029082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G029082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G029082P00AtanP2 = N3.frac (10600391069524640694197312233854684800920801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b27b9447cfbc57d
  have hBridge2 : q11EdgeS003G029082P00AtanP1 = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a59761bea29fe5d1
  have hBridge3 : q11EdgeS003G029082P00AtanDown = N3.frac (-57059829799) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57059829799 : Int) * (-57059829799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3255824176690848380401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P00AtanDown ^ 2) = (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) := pow_two q11EdgeS003G029082P00AtanDown
  have hBridge10 : (q11EdgeS003G029082P00AtanDown ^ 2) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3255824176690848380401 : Int) * (3255824176690848380401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10600391069524640694197312233854684800920801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P00AtanP1 * (q11EdgeS003G029082P00AtanDown ^ 2)) = N3.frac (10600391069524640694197312233854684800920801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10600391069524640694197312233854684800920801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10600391069524640694197312233854684800920801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P00AtanP1 * (q11EdgeS003G029082P00AtanDown ^ 2)) = q11EdgeS003G029082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P00AtanDown ^ 2) 1 q11EdgeS003G029082P00AtanP1 q11EdgeS003G029082P00AtanP2 q11EdgeS003G029082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_236a5e00c3d5e8fe : q11EdgeS003G029082P00AtanP3 = N3.frac (34513009526536085001879354297752317921183503312987462484321621201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G029082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P00AtanP3_exact : (q11EdgeS003G029082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G029082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G029082P00AtanP3 = N3.frac (34513009526536085001879354297752317921183503312987462484321621201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_236a5e00c3d5e8fe
  have hBridge2 : q11EdgeS003G029082P00AtanP2 = N3.frac (10600391069524640694197312233854684800920801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b27b9447cfbc57d
  have hBridge3 : q11EdgeS003G029082P00AtanDown = N3.frac (-57059829799) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57059829799 : Int) * (-57059829799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3255824176690848380401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P00AtanDown ^ 2) = (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) := pow_two q11EdgeS003G029082P00AtanDown
  have hBridge10 : (q11EdgeS003G029082P00AtanDown ^ 2) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10600391069524640694197312233854684800920801 : Int) * (3255824176690848380401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (34513009526536085001879354297752317921183503312987462484321621201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P00AtanP2 * (q11EdgeS003G029082P00AtanDown ^ 2)) = N3.frac (34513009526536085001879354297752317921183503312987462484321621201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34513009526536085001879354297752317921183503312987462484321621201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (34513009526536085001879354297752317921183503312987462484321621201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P00AtanP2 * (q11EdgeS003G029082P00AtanDown ^ 2)) = q11EdgeS003G029082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P00AtanDown ^ 2) 2 q11EdgeS003G029082P00AtanP2 q11EdgeS003G029082P00AtanP3 q11EdgeS003G029082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_83a09e9b33322fd5 : q11EdgeS003G029082P00AtanP4 = N3.frac (112368290826857755819681545313123118105629160169293945574243961511842295237897474481601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G029082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P00AtanP4_exact : (q11EdgeS003G029082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G029082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G029082P00AtanP4 = N3.frac (112368290826857755819681545313123118105629160169293945574243961511842295237897474481601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_83a09e9b33322fd5
  have hBridge2 : q11EdgeS003G029082P00AtanP3 = N3.frac (34513009526536085001879354297752317921183503312987462484321621201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_236a5e00c3d5e8fe
  have hBridge3 : q11EdgeS003G029082P00AtanDown = N3.frac (-57059829799) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57059829799 : Int) * (-57059829799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3255824176690848380401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P00AtanDown ^ 2) = (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) := pow_two q11EdgeS003G029082P00AtanDown
  have hBridge10 : (q11EdgeS003G029082P00AtanDown ^ 2) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34513009526536085001879354297752317921183503312987462484321621201 : Int) * (3255824176690848380401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (112368290826857755819681545313123118105629160169293945574243961511842295237897474481601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P00AtanP3 * (q11EdgeS003G029082P00AtanDown ^ 2)) = N3.frac (112368290826857755819681545313123118105629160169293945574243961511842295237897474481601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112368290826857755819681545313123118105629160169293945574243961511842295237897474481601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (112368290826857755819681545313123118105629160169293945574243961511842295237897474481601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P00AtanP3 * (q11EdgeS003G029082P00AtanDown ^ 2)) = q11EdgeS003G029082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P00AtanDown ^ 2) 3 q11EdgeS003G029082P00AtanP3 q11EdgeS003G029082P00AtanP4 q11EdgeS003G029082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3198a7cca77e981c : q11EdgeS003G029082P00AtanP5 = N3.frac (365851397967511963236987097571538265771970739924148425395126234083931137845386697873371548227878277923502001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G029082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P00AtanP5_exact : (q11EdgeS003G029082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G029082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G029082P00AtanP5 = N3.frac (365851397967511963236987097571538265771970739924148425395126234083931137845386697873371548227878277923502001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3198a7cca77e981c
  have hBridge2 : q11EdgeS003G029082P00AtanP4 = N3.frac (112368290826857755819681545313123118105629160169293945574243961511842295237897474481601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_83a09e9b33322fd5
  have hBridge3 : q11EdgeS003G029082P00AtanDown = N3.frac (-57059829799) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57059829799 : Int) * (-57059829799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3255824176690848380401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P00AtanDown ^ 2) = (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) := pow_two q11EdgeS003G029082P00AtanDown
  have hBridge10 : (q11EdgeS003G029082P00AtanDown ^ 2) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112368290826857755819681545313123118105629160169293945574243961511842295237897474481601 : Int) * (3255824176690848380401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (365851397967511963236987097571538265771970739924148425395126234083931137845386697873371548227878277923502001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P00AtanP4 * (q11EdgeS003G029082P00AtanDown ^ 2)) = N3.frac (365851397967511963236987097571538265771970739924148425395126234083931137845386697873371548227878277923502001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (365851397967511963236987097571538265771970739924148425395126234083931137845386697873371548227878277923502001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (365851397967511963236987097571538265771970739924148425395126234083931137845386697873371548227878277923502001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P00AtanP4 * (q11EdgeS003G029082P00AtanDown ^ 2)) = q11EdgeS003G029082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P00AtanDown ^ 2) 4 q11EdgeS003G029082P00AtanP4 q11EdgeS003G029082P00AtanP5 q11EdgeS003G029082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6607f4fe4b623a84 : q11EdgeS003G029082P00AtanP6 = N3.frac (1191147826578770558229503152691349564905726609352413129272343874775655549012028791484629350326244299527128463420196486764932682401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G029082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P00AtanP6_exact : (q11EdgeS003G029082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G029082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G029082P00AtanP6 = N3.frac (1191147826578770558229503152691349564905726609352413129272343874775655549012028791484629350326244299527128463420196486764932682401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6607f4fe4b623a84
  have hBridge2 : q11EdgeS003G029082P00AtanP5 = N3.frac (365851397967511963236987097571538265771970739924148425395126234083931137845386697873371548227878277923502001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3198a7cca77e981c
  have hBridge3 : q11EdgeS003G029082P00AtanDown = N3.frac (-57059829799) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57059829799 : Int) * (-57059829799 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3255824176690848380401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P00AtanDown ^ 2) = (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanDown) := pow_two q11EdgeS003G029082P00AtanDown
  have hBridge10 : (q11EdgeS003G029082P00AtanDown ^ 2) = N3.frac (3255824176690848380401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (365851397967511963236987097571538265771970739924148425395126234083931137845386697873371548227878277923502001 : Int) * (3255824176690848380401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1191147826578770558229503152691349564905726609352413129272343874775655549012028791484629350326244299527128463420196486764932682401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P00AtanP5 * (q11EdgeS003G029082P00AtanDown ^ 2)) = N3.frac (1191147826578770558229503152691349564905726609352413129272343874775655549012028791484629350326244299527128463420196486764932682401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1191147826578770558229503152691349564905726609352413129272343874775655549012028791484629350326244299527128463420196486764932682401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1191147826578770558229503152691349564905726609352413129272343874775655549012028791484629350326244299527128463420196486764932682401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P00AtanP5 * (q11EdgeS003G029082P00AtanDown ^ 2)) = q11EdgeS003G029082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P00AtanDown ^ 2) 5 q11EdgeS003G029082P00AtanP5 q11EdgeS003G029082P00AtanP6 q11EdgeS003G029082P00AtanP5_exact hBridge19
def q11EdgeS003G029082P00AtanSeries : QI := ⟨((-1145216303323581117690705456820264415876965289225392445894459398229676550221983499743619440651329560821825982590348834594909513092970916110167256872891073177353 : Rat) / (6435 * 2 ^ 520)), ((-1145216303303492598482396719278241483648054277874608413244281136900583656635997282230230062962352599706007270082644942920336218569477843981304207058298255169783 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G029082P00AtanShifted : QI := ⟨((406813297680844823508734664415000642999094921216525240403339925153607650431468783927820825504856076539243238869201618940828825245335954115308495861942570212476032007818772807 : Rat) / (613689422607421875 * 2 ^ 520)), ((406813297682760613995307283899421744163418684395624590188506386858387758301135798037742123348230412573181397266433708149036165131743544166037477815312759365241679311595830969 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G029082P00AtanPositive : QI := ⟨((2901954270668738947429402520081349463969357431880364918081176802666271835153821580906344440608896351924915292161831019623853722791075326606405918181632232655256166364425027911 : Rat) / (613689422607421875 * 2 ^ 520)), ((2901954270670654737926507273846676401600448632909007068138600310154195503983651084993115048942202728339190372081121705457694040583663341185607056657938808060170898205720903353 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G029082P00AtanValue : QI := ⟨((378690156569 : Rat) / 274877906944), ((757380313139 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9057ea4b83d37f9b : q11EdgeS003G029082P00AtanSeries.lo = N3.frac (-1145216303323581117690705456820264415876965289225392445894459398229676550221983499743619440651329560821825982590348834594909513092970916110167256872891073177353) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2739dfce1c2670ca : q11EdgeS003G029082P00AtanSeries.hi = N3.frac (-1145216303303492598482396719278241483648054277874608413244281136900583656635997282230230062962352599706007270082644942920336218569477843981304207058298255169783) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P00AtanSeries_exact : atser q11EdgeS003G029082P00AtanRatio = q11EdgeS003G029082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G029082P00AtanRatio q11EdgeS003G029082P00AtanDown q11EdgeS003G029082P00AtanUp q11EdgeS003G029082P00AtanH0 q11EdgeS003G029082P00AtanP6 q11EdgeS003G029082P00AtanSeries
    q11EdgeS003G029082P00AtanDown_exact q11EdgeS003G029082P00AtanUp_exact q11EdgeS003G029082P00AtanH0_exact q11EdgeS003G029082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P00AtanDown = N3.frac (-57059829799) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G029082P00AtanUp = N3.frac (-28529914899) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G029082P00AtanH0 = N3.frac (1277068064582915858589955176756017724339921812191288608331046992055414899311352325275234098027388446095554247647132317316579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_04973c85bffde70f
  have hBridge7 : q11EdgeS003G029082P00AtanP6 = N3.frac (1191147826578770558229503152691349564905726609352413129272343874775655549012028791484629350326244299527128463420196486764932682401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6607f4fe4b623a84
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-57059829799 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57059829798 rfl
  have hBridge11 : q11EdgeS003G029082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-57059829799 : Int) * (1277068064582915858589955176756017724339921812191288608331046992055414899311352325275234098027388446095554247647132317316579 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-72869286406839518814280794516737332299863238224602571221857114814152879331034485988727743463324066374671411461316866236516458140937621 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanH0) = N3.frac (-72869286406839518814280794516737332299863238224602571221857114814152879331034485988727743463324066374671411461316866236516458140937621) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G029082P00AtanDown) = N3.frac (57059829799) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-57059829799) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (57059829799 : Int) * (1191147826578770558229503152691349564905726609352413129272343874775655549012028791484629350326244299527128463420196486764932682401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (67966692250033416519247668672902314953133463810074054766212926212499074935276265445800611254215444853911926305964808953944814979493582667399 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G029082P00AtanDown) * q11EdgeS003G029082P00AtanP6) = N3.frac (67966692250033416519247668672902314953133463810074054766212926212499074935276265445800611254215444853911926305964808953944814979493582667399) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (67966692250033416519247668672902314953133463810074054766212926212499074935276265445800611254215444853911926305964808953944814979493582667399 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (67966692250033416519247668672902314953133463810074054766212926212499074935276265445800611254215444853911926305964808953944814979493582667399 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G029082P00AtanDown) * q11EdgeS003G029082P00AtanP6) / (13 : Rat)) = N3.frac (67966692250033416519247668672902314953133463810074054766212926212499074935276265445800611254215444853911926305964808953944814979493582667399) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-72869286406839518814280794516737332299863238224602571221857114814152879331034485988727743463324066374671411461316866236516458140937621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (67966692250033416519247668672902314953133463810074054766212926212499074935276265445800611254215444853911926305964808953944814979493582667399 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1145216303323581117690705456820264415876965289225392445894459398229676550221983499743619440651329560821825982590348834594909513092970916110167256872891073177353 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanH0) - (((-q11EdgeS003G029082P00AtanDown) * q11EdgeS003G029082P00AtanP6) / (13 : Rat))) = N3.frac (-1145216303323581117690705456820264415876965289225392445894459398229676550221983499743619440651329560821825982590348834594909513092970916110167256872891073177353) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-72869286406839518814280794516737332299863238224602571221857114814152879331034485988727743463324066374671411461316866236516458140937621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (67966692250033416519247668672902314953133463810074054766212926212499074935276265445800611254215444853911926305964808953944814979493582667399 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1145216303323581050403680129287182061821773303052100642292330226256362331671186549369535254727826769479220840917058429222102470187810051704800427174244232452343 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanH0) + (((-q11EdgeS003G029082P00AtanDown) * q11EdgeS003G029082P00AtanP6) / (13 : Rat))) = N3.frac (-1145216303323581050403680129287182061821773303052100642292330226256362331671186549369535254727826769479220840917058429222102470187810051704800427174244232452343) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-28529914899 : Int) * 1099511627776 - (-57059829799 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G029082P00AtanUp - q11EdgeS003G029082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-1145216303323581050403680129287182061821773303052100642292330226256362331671186549369535254727826769479220840917058429222102470187810051704800427174244232452343 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1145216303303492598482396719278241483648054277874608413244281136900583656635997282230230062962352599706007270082644942920336218569477843981304207058298255169783 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanH0) + (((-q11EdgeS003G029082P00AtanDown) * q11EdgeS003G029082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G029082P00AtanUp - q11EdgeS003G029082P00AtanDown)) = N3.frac (-1145216303303492598482396719278241483648054277874608413244281136900583656635997282230230062962352599706007270082644942920336218569477843981304207058298255169783) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G029082P00AtanSeries.lo = N3.frac (-1145216303323581117690705456820264415876965289225392445894459398229676550221983499743619440651329560821825982590348834594909513092970916110167256872891073177353) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9057ea4b83d37f9b
  have hBridge53 : q11EdgeS003G029082P00AtanSeries.hi = N3.frac (-1145216303303492598482396719278241483648054277874608413244281136900583656635997282230230062962352599706007270082644942920336218569477843981304207058298255169783) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2739dfce1c2670ca
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-1145216303323581117690705456820264415876965289225392445894459398229676550221983499743619440651329560821825982590348834594909513092970916110167256872891073177353 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1145216303323581117690705456820264415876965289225392445894459398229676550221983499743619440651329560821825982590348834594909513092970916110167256872891073177353 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanH0) - (((-q11EdgeS003G029082P00AtanDown) * q11EdgeS003G029082P00AtanP6) / (13 : Rat))) = q11EdgeS003G029082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-1145216303303492598482396719278241483648054277874608413244281136900583656635997282230230062962352599706007270082644942920336218569477843981304207058298255169783 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1145216303303492598482396719278241483648054277874608413244281136900583656635997282230230062962352599706007270082644942920336218569477843981304207058298255169783 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G029082P00AtanDown * q11EdgeS003G029082P00AtanH0) + (((-q11EdgeS003G029082P00AtanDown) * q11EdgeS003G029082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G029082P00AtanUp - q11EdgeS003G029082P00AtanDown)) = q11EdgeS003G029082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7ff0a498c0e33cf1 : q11EdgeS003G029082P00AtanShifted.lo = N3.frac (406813297680844823508734664415000642999094921216525240403339925153607650431468783927820825504856076539243238869201618940828825245335954115308495861942570212476032007818772807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f1a168925485b30 : q11EdgeS003G029082P00AtanShifted.hi = N3.frac (406813297682760613995307283899421744163418684395624590188506386858387758301135798037742123348230412573181397266433708149036165131743544166037477815312759365241679311595830969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P00AtanShifted_exact : atanS q11EdgeS003G029082P00AtanReduced = q11EdgeS003G029082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G029082P00AtanReduced q11EdgeS003G029082P00AtanRatio q11EdgeS003G029082P00AtanIndex q11EdgeS003G029082P00AtanSeries q11EdgeS003G029082P00AtanShifted
    q11EdgeS003G029082P00AtanIndex_exact q11EdgeS003G029082P00AtanRatio_exact q11EdgeS003G029082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G029082P00AtanSeries.lo = N3.frac (-1145216303323581117690705456820264415876965289225392445894459398229676550221983499743619440651329560821825982590348834594909513092970916110167256872891073177353) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9057ea4b83d37f9b
  have hBridge9 : q11EdgeS003G029082P00AtanSeries.hi = N3.frac (-1145216303303492598482396719278241483648054277874608413244281136900583656635997282230230062962352599706007270082644942920336218569477843981304207058298255169783) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2739dfce1c2670ca
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1145216303323581117690705456820264415876965289225392445894459398229676550221983499743619440651329560821825982590348834594909513092970916110167256872891073177353 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (406813297680844823508734664415000642999094921216525240403339925153607650431468783927820825504856076539243238869201618940828825245335954115308495861942570212476032007818772807 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G029082P00AtanSeries.lo) = N3.frac (406813297680844823508734664415000642999094921216525240403339925153607650431468783927820825504856076539243238869201618940828825245335954115308495861942570212476032007818772807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1145216303303492598482396719278241483648054277874608413244281136900583656635997282230230062962352599706007270082644942920336218569477843981304207058298255169783 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (406813297682760613995307283899421744163418684395624590188506386858387758301135798037742123348230412573181397266433708149036165131743544166037477815312759365241679311595830969 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G029082P00AtanSeries.hi) = N3.frac (406813297682760613995307283899421744163418684395624590188506386858387758301135798037742123348230412573181397266433708149036165131743544166037477815312759365241679311595830969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G029082P00AtanShifted.lo = N3.frac (406813297680844823508734664415000642999094921216525240403339925153607650431468783927820825504856076539243238869201618940828825245335954115308495861942570212476032007818772807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ff0a498c0e33cf1
  have hBridge21 : q11EdgeS003G029082P00AtanShifted.hi = N3.frac (406813297682760613995307283899421744163418684395624590188506386858387758301135798037742123348230412573181397266433708149036165131743544166037477815312759365241679311595830969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f1a168925485b30
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (406813297680844823508734664415000642999094921216525240403339925153607650431468783927820825504856076539243238869201618940828825245335954115308495861942570212476032007818772807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (406813297680844823508734664415000642999094921216525240403339925153607650431468783927820825504856076539243238869201618940828825245335954115308495861942570212476032007818772807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G029082P00AtanSeries.lo) = q11EdgeS003G029082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (406813297682760613995307283899421744163418684395624590188506386858387758301135798037742123348230412573181397266433708149036165131743544166037477815312759365241679311595830969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (406813297682760613995307283899421744163418684395624590188506386858387758301135798037742123348230412573181397266433708149036165131743544166037477815312759365241679311595830969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G029082P00AtanSeries.hi) = q11EdgeS003G029082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G029082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_82ef1e12f8800740 : q11EdgeS003G029082P00AtanPositive.lo = N3.frac (2901954270668738947429402520081349463969357431880364918081176802666271835153821580906344440608896351924915292161831019623853722791075326606405918181632232655256166364425027911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff4563a4cc96e22f : q11EdgeS003G029082P00AtanPositive.hi = N3.frac (2901954270670654737926507273846676401600448632909007068138600310154195503983651084993115048942202728339190372081121705457694040583663341185607056657938808060170898205720903353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P00AtanPositive_exact : atanP q11EdgeS003G029082P00AtanMagnitude = q11EdgeS003G029082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G029082P00AtanMagnitude q11EdgeS003G029082P00AtanReduced q11EdgeS003G029082P00AtanShifted q11EdgeS003G029082P00AtanPositive
    q11EdgeS003G029082P00AtanReduced_exact q11EdgeS003G029082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P00AtanMagnitude = N3.frac (10714979071202207231679) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (1 : Int) * 2095497579050000000000 < (10714979071202207231679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8619481492152207231678 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G029082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G029082P00AtanShifted.lo = N3.frac (406813297680844823508734664415000642999094921216525240403339925153607650431468783927820825504856076539243238869201618940828825245335954115308495861942570212476032007818772807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ff0a498c0e33cf1
  have hBridge24 : q11EdgeS003G029082P00AtanShifted.hi = N3.frac (406813297682760613995307283899421744163418684395624590188506386858387758301135798037742123348230412573181397266433708149036165131743544166037477815312759365241679311595830969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f1a168925485b30
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (406813297682760613995307283899421744163418684395624590188506386858387758301135798037742123348230412573181397266433708149036165131743544166037477815312759365241679311595830969 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2901954270668738947429402520081349463969357431880364918081176802666271835153821580906344440608896351924915292161831019623853722791075326606405918181632232655256166364425027911 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082P00AtanShifted.hi) = N3.frac (2901954270668738947429402520081349463969357431880364918081176802666271835153821580906344440608896351924915292161831019623853722791075326606405918181632232655256166364425027911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (406813297680844823508734664415000642999094921216525240403339925153607650431468783927820825504856076539243238869201618940828825245335954115308495861942570212476032007818772807 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2901954270670654737926507273846676401600448632909007068138600310154195503983651084993115048942202728339190372081121705457694040583663341185607056657938808060170898205720903353 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082P00AtanShifted.lo) = N3.frac (2901954270670654737926507273846676401600448632909007068138600310154195503983651084993115048942202728339190372081121705457694040583663341185607056657938808060170898205720903353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G029082P00AtanPositive.lo = N3.frac (2901954270668738947429402520081349463969357431880364918081176802666271835153821580906344440608896351924915292161831019623853722791075326606405918181632232655256166364425027911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82ef1e12f8800740
  have hBridge46 : q11EdgeS003G029082P00AtanPositive.hi = N3.frac (2901954270670654737926507273846676401600448632909007068138600310154195503983651084993115048942202728339190372081121705457694040583663341185607056657938808060170898205720903353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff4563a4cc96e22f
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2901954270668738947429402520081349463969357431880364918081176802666271835153821580906344440608896351924915292161831019623853722791075326606405918181632232655256166364425027911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2901954270668738947429402520081349463969357431880364918081176802666271835153821580906344440608896351924915292161831019623853722791075326606405918181632232655256166364425027911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082P00AtanShifted.hi) = q11EdgeS003G029082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2901954270670654737926507273846676401600448632909007068138600310154195503983651084993115048942202728339190372081121705457694040583663341185607056657938808060170898205720903353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2901954270670654737926507273846676401600448632909007068138600310154195503983651084993115048942202728339190372081121705457694040583663341185607056657938808060170898205720903353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082P00AtanShifted.lo) = q11EdgeS003G029082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G029082P00AtanValue_exact : atanI q11EdgeS003G029082P00AtanArgument = q11EdgeS003G029082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G029082P00AtanArgument q11EdgeS003G029082P00AtanMagnitude q11EdgeS003G029082P00AtanPositive q11EdgeS003G029082P00AtanValue
    q11EdgeS003G029082P00AtanMagnitude_exact q11EdgeS003G029082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P00AtanArgument = N3.frac (10714979071202207231679) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (0 : Int) * 2095497579050000000000 ≤ (10714979071202207231679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10714979071202207231679 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G029082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082P00AtanPositive.lo = N3.frac (2901954270668738947429402520081349463969357431880364918081176802666271835153821580906344440608896351924915292161831019623853722791075326606405918181632232655256166364425027911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82ef1e12f8800740
  have hBridge10 : q11EdgeS003G029082P00AtanPositive.hi = N3.frac (2901954270670654737926507273846676401600448632909007068138600310154195503983651084993115048942202728339190372081121705457694040583663341185607056657938808060170898205720903353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff4563a4cc96e22f
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1514760626276 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2901954270668738947429402520081349463969357431880364918081176802666271835153821580906344440608896351924915292161831019623853722791075326606405918181632232655256166364425027911 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 929301168454612054289316933480056405914010765816159994076822561634329929877161171747189809137778198823232443266044361848902759723464174472033713847680265610422456737842855936 rfl
  have hInt13 : (2901954270668738947429402520081349463969357431880364918081176802666271835153821580906344440608896351924915292161831019623853722791075326606405918181632232655256166364425027911 : Int) * 1099511627776 < ((1514760626276 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1177125687726555239064170636428503648537398390812552197955675433735532168109246904320194495273941126303363137970040543845528544863813075957783193656083190389577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS003G029082P00AtanPositive.lo) = N3.frac (1514760626276) 1099511627776 := root129_rdn_cert (1514760626276 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1514760626278 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2901954270670654737926507273846676401600448632909007068138600310154195503983651084993115048942202728339190372081121705457694040583663341185607056657938808060170898205720903353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 929308240222884788638115667153812181575777617829620392698602343788259014886749011347249792105826118788429546511151137540054512861650363838443938213799926916188161206206332927 rfl
  have hInt17 : (2901954270670654737926507273846676401600448632909007068138600310154195503983651084993115048942202728339190372081121705457694040583663341185607056657938808060170898205720903353 : Int) * 1099511627776 ≤ (1514760626278 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1177118615958282504715371902754747872875631538799091799333895651581603083099659064720134512305893206338166034724933768154376791725626886591372969289963529083811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS003G029082P00AtanPositive.hi) = N3.frac (1514760626278) 1099511627776 := root129_rup_cert (1514760626278 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G029082P00AtanValue.lo = N3.frac (378690156569) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G029082P00AtanValue.hi = N3.frac (757380313139) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1514760626276 : Int) * 274877906944 = (378690156569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G029082P00AtanPositive.lo) = q11EdgeS003G029082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1514760626278 : Int) * 549755813888 = (757380313139 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G029082P00AtanPositive.hi) = q11EdgeS003G029082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G029082P00 : EV := ⟨⟨((9947531999 : Rat) / 274877906944), ((310860375 : Rat) / 8589934592)⟩, ⟨((822463677523 : Rat) / 1099511627776), ((205615919381 : Rat) / 274877906944)⟩, ⟨((378690156569 : Rat) / 274877906944), ((757380313139 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G029082P00AtU_exact : edge q11EdgeS003G029082P00U q11EdgeS003G029082Y = q11EdgeS003G029082P00 := by
  refine q11Edge082_exact q11EdgeS003G029082P00U q11EdgeS003G029082Y q11EdgeS003G029082P00LogArgument q11EdgeS003G029082P00AtanArgument q11EdgeS003G029082P00LogValue q11EdgeS003G029082P00AtanValue q11EdgeS003G029082P00
    q11EdgeS003G029082P00LogArgument_exact q11EdgeS003G029082P00AtanArgument_exact q11EdgeS003G029082P00LogValue_exact q11EdgeS003G029082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P00U = N3.frac (10714979071202207231679) (5167468587700631605000) := rfl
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
  have hInt18 : (0 : Int) * 5167468587700631605000 ≤ (10714979071202207231679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10714979071202207231679 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G029082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1033493717540126321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033493717540126320 rfl
  have hInt22 : (0 : Int) * 1033493717540126321 ≤ (419099515810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419099515810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G029082P00LogValue.lo = N3.frac (822463677523) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G029082P00LogValue.hi = N3.frac (205615919381) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (822463677523 : Int) * (1099511627776 : Int) = (822463677523 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P00LogValue.lo) = N3.frac (822463677523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (205615919381 : Int) * (274877906944 : Int) = (205615919381 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P00LogValue.hi) = N3.frac (205615919381) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G029082P00AtanValue.lo = N3.frac (378690156569) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G029082P00AtanValue.hi = N3.frac (757380313139) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((822463677523 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-277047950253 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P00LogValue.lo) - (1 : Rat)) = N3.frac (-277047950253) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5681691798344069268996861460480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10714979071202207231679 : Int) * (-277047950253 : Int) * (5681691798344069268996861460480000 : Int) = (-2968562988680365254026000437664787 : Int) * 5167468587700631605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2968562988680365254026000437664787) (5681691798344069268996861460480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2219410858728152058201899008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (419099515810000000 : Int) * (378690156569 : Int) * (2219410858728152058201899008 : Int) = (1239912978594382741061640625 : Int) * 1033493717540126321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G029082Y * q11EdgeS003G029082P00AtanValue.lo) = N3.frac (1239912978594382741061640625) (2219410858728152058201899008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5681691798344069268996861460480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2219410858728152058201899008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5681691798344069268996861460480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2968562988680365254026000437664787 : Int) * 2219410858728152058201899008 + (1239912978594382741061640625 : Int) * 5681691798344069268996861460480000) * (5681691798344069268996861460480000 : Int) = (205614236521254563091799562335213 : Int) * 5681691798344069268996861460480000 * 2219410858728152058201899008 := rfl
  have hBridge57 : ((q11EdgeS003G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P00AtanValue.lo)) = N3.frac (205614236521254563091799562335213) (5681691798344069268996861460480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((205615919381 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-69261987563 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P00LogValue.hi) - (1 : Rat)) = N3.frac (-69261987563) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1420422949586017317249215365120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10714979071202207231679 : Int) * (-69261987563 : Int) * (1420422949586017317249215365120000 : Int) = (-742140747167412568738699557608277 : Int) * 5167468587700631605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P00LogValue.hi) - (1 : Rat))) = N3.frac (-742140747167412568738699557608277) (1420422949586017317249215365120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (419099515810000000 : Int) * (757380313139 : Int) * (4438821717456304116403798016 : Int) = (2479825957192039697090546875 : Int) * 1033493717540126321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G029082Y * q11EdgeS003G029082P00AtanValue.hi) = N3.frac (2479825957192039697090546875) (4438821717456304116403798016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1420422949586017317249215365120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1420422949586017317249215365120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-742140747167412568738699557608277 : Int) * 4438821717456304116403798016 + (2479825957192039697090546875 : Int) * 1420422949586017317249215365120000) * (1420422949586017317249215365120000 : Int) = (51403559134040134330275442391723 : Int) * 1420422949586017317249215365120000 * 4438821717456304116403798016 := rfl
  have hBridge77 : ((q11EdgeS003G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P00AtanValue.hi)) = N3.frac (51403559134040134330275442391723) (1420422949586017317249215365120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5681691798344069268996861460480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (39790127996 : Int) * 5681691798344069268996861460480000 ≤ (205614236521254563091799562335213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1470135225856956065535729795596288 rfl
  have hInt80 : (205614236521254563091799562335213 : Int) * 1099511627776 < ((39790127996 : Int)+1) * 5681691798344069268996861460480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4211556572487113203461131664883711 rfl
  have hBridge81 : (rdn ((q11EdgeS003G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P00AtanValue.lo))) = N3.frac (39790127996) 1099511627776 := root129_rdn_cert (39790127996 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1420422949586017317249215365120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((39790128000 : Int)-1) * 1420422949586017317249215365120000 < (51403559134040134330275442391723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203587954817981302119550364418047 rfl
  have hInt84 : (51403559134040134330275442391723 : Int) * 1099511627776 ≤ (39790128000 : Int) * 1420422949586017317249215365120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1216834994768036015129665000701952 rfl
  have hBridge85 : (rup ((q11EdgeS003G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P00AtanValue.hi))) = N3.frac (39790128000) 1099511627776 := root129_rup_cert (39790128000 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G029082P00.g.lo = N3.frac (9947531999) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (39790127996 : Int) * 274877906944 = (9947531999 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P00AtanValue.lo))) = q11EdgeS003G029082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G029082P00.g.hi = N3.frac (310860375) (8589934592) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (39790128000 : Int) * 8589934592 = (310860375 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P00AtanValue.hi))) = q11EdgeS003G029082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G029082P00.l.lo = N3.frac (822463677523) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (822463677523 : Int) * 1099511627776 = (822463677523 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P00LogValue.lo) = q11EdgeS003G029082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G029082P00.l.hi = N3.frac (205615919381) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (205615919381 : Int) * 274877906944 = (205615919381 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P00LogValue.hi) = q11EdgeS003G029082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G029082P00.a.lo = N3.frac (378690156569) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (378690156569 : Int) * 274877906944 = (378690156569 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G029082P00AtanValue.lo = q11EdgeS003G029082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G029082P00.a.hi = N3.frac (757380313139) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (757380313139 : Int) * 549755813888 = (757380313139 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G029082P00AtanValue.hi = q11EdgeS003G029082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G029082P00_exact : edge (q11EdgeS003G029082X - pinnedEdge 0) q11EdgeS003G029082Y = q11EdgeS003G029082P00 := by
  rw [q11EdgeS003G029082P00U_exact]
  exact q11EdgeS003G029082P00AtU_exact

end Li2Lean.P0.Q11Data
end
