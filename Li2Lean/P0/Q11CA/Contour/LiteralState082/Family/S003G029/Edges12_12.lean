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
def q11EdgeS003G029082F03U : Rat := ((30092986275079575750429 : Rat) / 5167468587700631605000)
def q11EdgeS003G029082F03LogArgument : Rat := ((909978933055932130554874277024006338493684041 : Rat) / 26702731604872760189284668915924876025000000)
def q11EdgeS003G029082F03AtanArgument : Rat := ((30092986275079575750429 : Rat) / 2095497579050000000000)
theorem q11EdgeS003G029082F03U_exact : q11EdgeS003G029082X + frequencyEdge 3 = q11EdgeS003G029082F03U := by
  have hBridge1 : q11EdgeS003G029082X = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12006846218127365132929 : Int) * 2 + (7 : Int) * 5167468587700631605000) * (5167468587700631605000 : Int) = (30092986275079575750429 : Int) * 5167468587700631605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G029082X + frequencyEdge 3) = N3.frac (30092986275079575750429) (5167468587700631605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G029082F03U = N3.frac (30092986275079575750429) (5167468587700631605000) := rfl
  have hInt9 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30092986275079575750429 : Int) * 5167468587700631605000 = (30092986275079575750429 : Int) * 5167468587700631605000 := rfl
  have hBridge12 : (q11EdgeS003G029082X + frequencyEdge 3) = q11EdgeS003G029082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G029082F03LogArgument_exact : q11EdgeS003G029082F03U ^ 2 + q11EdgeS003G029082Y ^ 2 = q11EdgeS003G029082F03LogArgument := by
  have hBridge1 : q11EdgeS003G029082F03U = N3.frac (30092986275079575750429) (5167468587700631605000) := rfl
  have hInt2 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30092986275079575750429 : Int) * (30092986275079575750429 : Int) * (26702731604872760189284668915924876025000000 : Int) = (905587822952127719555971777024006338493684041 : Int) * 5167468587700631605000 * 5167468587700631605000 := rfl
  have hBridge6 : (q11EdgeS003G029082F03U * q11EdgeS003G029082F03U) = N3.frac (905587822952127719555971777024006338493684041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F03U ^ 2) = (q11EdgeS003G029082F03U * q11EdgeS003G029082F03U) := pow_two q11EdgeS003G029082F03U
  have hBridge8 : (q11EdgeS003G029082F03U ^ 2) = N3.frac (905587822952127719555971777024006338493684041) (26702731604872760189284668915924876025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((905587822952127719555971777024006338493684041 : Int) * 1068109264194910407571386756636995041 + (175644404152176439956100000000000000 : Int) * 26702731604872760189284668915924876025000000) * (26702731604872760189284668915924876025000000 : Int) = (909978933055932130554874277024006338493684041 : Int) * 26702731604872760189284668915924876025000000 * 1068109264194910407571386756636995041 := rfl
  have hBridge21 : ((q11EdgeS003G029082F03U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = N3.frac (909978933055932130554874277024006338493684041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G029082F03LogArgument = N3.frac (909978933055932130554874277024006338493684041) (26702731604872760189284668915924876025000000) := rfl
  have hInt23 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (909978933055932130554874277024006338493684041 : Int) * 26702731604872760189284668915924876025000000 = (909978933055932130554874277024006338493684041 : Int) * 26702731604872760189284668915924876025000000 := rfl
  have hBridge26 : ((q11EdgeS003G029082F03U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = q11EdgeS003G029082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G029082F03AtanArgument_exact : q11EdgeS003G029082F03U / q11EdgeS003G029082Y = q11EdgeS003G029082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G029082F03U = N3.frac (30092986275079575750429) (5167468587700631605000) := rfl
  have hBridge2 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (419099515810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30092986275079575750429 : Int) * 1033493717540126321 * (2095497579050000000000 : Int) = (30092986275079575750429 : Int) * 5167468587700631605000 * (419099515810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G029082F03U / q11EdgeS003G029082Y) = N3.frac (30092986275079575750429) (2095497579050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G029082F03AtanArgument = N3.frac (30092986275079575750429) (2095497579050000000000) := rfl
  have hInt10 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30092986275079575750429 : Int) * 2095497579050000000000 = (30092986275079575750429 : Int) * 2095497579050000000000 := rfl
  have hBridge13 : (q11EdgeS003G029082F03U / q11EdgeS003G029082Y) = q11EdgeS003G029082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G029082F03LogK : Int := 5
def q11EdgeS003G029082F03LogDown : Rat := ((1170915340155 : Rat) / 1099511627776)
def q11EdgeS003G029082F03LogUp : Rat := ((292728835039 : Rat) / 274877906944)
def q11EdgeS003G029082F03LogY : Rat := ((71403712379 : Rat) / 2270426967931)
theorem q11EdgeS003G029082F03LogK_exact : logRed q11EdgeS003G029082F03LogArgument = q11EdgeS003G029082F03LogK := by
  have hBridge1 : q11EdgeS003G029082F03LogArgument = N3.frac (909978933055932130554874277024006338493684041) (26702731604872760189284668915924876025000000) := rfl
  have hInt2 : (26702731604872760189284668915924876025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5708774249211594899563183234087933086066439 : Int) * 909978933055932130554874277024006338493684041 + (194544302703727111996328034997265871657160256 : Int) * 26702731604872760189284668915924876025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G029082F03LogArgument.num = (909978933055932130554874277024006338493684041 : Int) ∧ q11EdgeS003G029082F03LogArgument.den = (26702731604872760189284668915924876025000000 : Nat) := N3.canonical hInt2 (-5708774249211594899563183234087933086066439) (194544302703727111996328034997265871657160256) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 909978933055932130554874277024006338493684041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (909978933055932130554874277024006338493684041 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 909978933055932130554874277024006338493684041 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26702731604872760189284668915924876025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26702731604872760189284668915924876025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26702731604872760189284668915924876025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (854487411355928326057109405309596032800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (909978933055932130554874277024006338493684041 : Int) * 1 * (854487411355928326057109405309596032800000000 : Int) = (909978933055932130554874277024006338493684041 : Int) * 26702731604872760189284668915924876025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G029082F03LogArgument / pow2z (5 : Int)) = N3.frac (909978933055932130554874277024006338493684041) (854487411355928326057109405309596032800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (854487411355928326057109405309596032800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 854487411355928326057109405309596032799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (909978933055932130554874277024006338493684041 : Int) * 3 ≤ (4 : Int) * 854487411355928326057109405309596032800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 688012846255916912563814790166365115718947877 rfl
  have hBridge42 : (q11EdgeS003G029082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (854487411355928326057109405309596032800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 854487411355928326057109405309596032799999999 rfl
  have hInt45 : (2 : Int) * 854487411355928326057109405309596032800000000 ≤ (909978933055932130554874277024006338493684041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1020961976455939739550404020452826949881052123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G029082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G029082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G029082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 909978933055932130554874277024006338493684041 : Int) - (Nat.log2 26702731604872760189284668915924876025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G029082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G029082F03LogDown_exact : rdn (q11EdgeS003G029082F03LogArgument / pow2z q11EdgeS003G029082F03LogK) = q11EdgeS003G029082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G029082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G029082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F03LogArgument = N3.frac (909978933055932130554874277024006338493684041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854487411355928326057109405309596032800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (909978933055932130554874277024006338493684041 : Int) * 1 * (854487411355928326057109405309596032800000000 : Int) = (909978933055932130554874277024006338493684041 : Int) * 26702731604872760189284668915924876025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F03LogArgument / pow2z q11EdgeS003G029082F03LogK) = N3.frac (909978933055932130554874277024006338493684041) (854487411355928326057109405309596032800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (854487411355928326057109405309596032800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1170915340155 : Int) * 854487411355928326057109405309596032800000000 ≤ (909978933055932130554874277024006338493684041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203445238409553147560964434481650730943522816 rfl
  have hInt18 : (909978933055932130554874277024006338493684041 : Int) * 1099511627776 < ((1170915340155 : Int)+1) * 854487411355928326057109405309596032800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 651042172946375178496144970827945301856477183 rfl
  have hBridge19 : (rdn (q11EdgeS003G029082F03LogArgument / pow2z q11EdgeS003G029082F03LogK)) = N3.frac (1170915340155) 1099511627776 := root129_rdn_cert (1170915340155 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082F03LogDown = N3.frac (1170915340155) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1170915340155 : Int) * 1099511627776 = (1170915340155 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G029082F03LogArgument / pow2z q11EdgeS003G029082F03LogK)) = q11EdgeS003G029082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082F03LogUp_exact : rup (q11EdgeS003G029082F03LogArgument / pow2z q11EdgeS003G029082F03LogK) = q11EdgeS003G029082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G029082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G029082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F03LogArgument = N3.frac (909978933055932130554874277024006338493684041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854487411355928326057109405309596032800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (909978933055932130554874277024006338493684041 : Int) * 1 * (854487411355928326057109405309596032800000000 : Int) = (909978933055932130554874277024006338493684041 : Int) * 26702731604872760189284668915924876025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F03LogArgument / pow2z q11EdgeS003G029082F03LogK) = N3.frac (909978933055932130554874277024006338493684041) (854487411355928326057109405309596032800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (854487411355928326057109405309596032800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1170915340156 : Int)-1) * 854487411355928326057109405309596032800000000 < (909978933055932130554874277024006338493684041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203445238409553147560964434481650730943522815 rfl
  have hInt18 : (909978933055932130554874277024006338493684041 : Int) * 1099511627776 ≤ (1170915340156 : Int) * 854487411355928326057109405309596032800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 651042172946375178496144970827945301856477184 rfl
  have hBridge19 : (rup (q11EdgeS003G029082F03LogArgument / pow2z q11EdgeS003G029082F03LogK)) = N3.frac (1170915340156) 1099511627776 := root129_rup_cert (1170915340156 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082F03LogUp = N3.frac (292728835039) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1170915340156 : Int) * 274877906944 = (292728835039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G029082F03LogArgument / pow2z q11EdgeS003G029082F03LogK)) = q11EdgeS003G029082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082F03LogY_exact : logCoordinate q11EdgeS003G029082F03LogDown = q11EdgeS003G029082F03LogY := by
  have hBridge1 : q11EdgeS003G029082F03LogDown = N3.frac (1170915340155) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1170915340155 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (71403712379 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G029082F03LogDown - (1 : Rat)) = N3.frac (71403712379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1170915340155 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2270426967931 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G029082F03LogDown + (1 : Rat)) = N3.frac (2270426967931) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71403712379 : Int) * 1099511627776 * (2270426967931 : Int) = (71403712379 : Int) * 1099511627776 * (2270426967931 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G029082F03LogDown - (1 : Rat)) / (q11EdgeS003G029082F03LogDown + (1 : Rat))) = N3.frac (71403712379) (2270426967931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G029082F03LogDown = ((q11EdgeS003G029082F03LogDown - (1 : Rat)) / (q11EdgeS003G029082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G029082F03LogDown = N3.frac (71403712379) (2270426967931) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G029082F03LogY = N3.frac (71403712379) (2270426967931) := rfl
  have hInt23 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71403712379 : Int) * 2270426967931 = (71403712379 : Int) * 2270426967931 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G029082F03LogDown = q11EdgeS003G029082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G029082F03LogH0 : Rat := ((12616004908298808882513620627595486134417009817959569834155946635282750720957571199446703320703020009513365759068114793951141388 : Rat) / 12611844444999688045106905982220566164059885927357958149212771751179494247443241173040526270197290916777744067529223085707910465)
def q11EdgeS003G029082F03LogH1 : Rat := ((816018700370458243879080045905957072164615827574919739560419621682896669627387669486566513895653232003 : Rat) / 2446603159237803509979993810260573668357982733189089665662024941279483845988165148403236905787661801065)
def q11EdgeS003G029082F03LogH2 : Rat := ((94991643489636218158037686483275029802872543442613345609553899871249048453728 : Rat) / 474622648962790071852249955500629228821461519804427281322526987964104527795665)
def q11EdgeS003G029082F03LogH3 : Rat := ((2632689098754231737560838980684130829139038905036159 : Rat) / 18414646286865234449567056741059302657606596686650853)
def q11EdgeS003G029082F03LogH4 : Rat := ((56749111195065421747185140 : Rat) / 510329023054127056139655339)
def q11EdgeS003G029082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082F03LogP1 : Rat := ((5098490141502957839641 : Rat) / 5154838616708354102420761)
def q11EdgeS003G029082F03LogP2 : Rat := ((25994601723002851054749561547218341871008881 : Rat) / 26572361164307697618422881300229873964800283819121)
def q11EdgeS003G029082F03LogP3 : Rat := ((132533220617025837742461821034345959691787176142315021676884851721 : Rat) / 136976233466894681631240968398449993887867682483240196629877918604359171081)
def q11EdgeS003G029082F03LogP4 : Rat := ((675719318737542792794410647986146095912117732179801695258685403758833472829312780872161 : Rat) / 706090377846407939388165601806803367491481308279679557189617587670846708798893260722434893445212641)
def q11EdgeS003G029082F03LogP5 : Rat := ((3445148285006456824383831343207453855564491627647362498581895262108114646197245293546514868070833124359134201 : Rat) / 3639781946608856578674431740900596295543978622614129335992141919532321572133691536231032112611050769632826570715504498039801)
def q11EdgeS003G029082F03LogP6 : Rat := ((17565054567121242579132876179278023943658122764120033479264868704611183366879589060332474528576568371390865024685104771360156661841 : Rat) / 18762488534777238613154009668521308950782220864057462145029140306895889542172846179004415880727982496777683593889145404519660926662186385713426708561)
theorem q11EdgeS003G029082F03LogH6_exact : hsum (q11EdgeS003G029082F03LogY ^ 2) 6 0 = q11EdgeS003G029082F03LogH6 := by
  have hBridge1 : q11EdgeS003G029082F03LogY = N3.frac (71403712379) (2270426967931) := rfl
  have hInt2 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71403712379 : Int) * (71403712379 : Int) * (5154838616708354102420761 : Int) = (5098490141502957839641 : Int) * 2270426967931 * 2270426967931 := rfl
  have hBridge6 : (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) = N3.frac (5098490141502957839641) (5154838616708354102420761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F03LogY ^ 2) = (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) := pow_two q11EdgeS003G029082F03LogY
  have hBridge8 : (q11EdgeS003G029082F03LogY ^ 2) = N3.frac (5098490141502957839641) (5154838616708354102420761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G029082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G029082F03LogH5_exact : hsum (q11EdgeS003G029082F03LogY ^ 2) 5 1 = q11EdgeS003G029082F03LogH5 := by
  have hBridge1 : q11EdgeS003G029082F03LogY = N3.frac (71403712379) (2270426967931) := rfl
  have hInt2 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71403712379 : Int) * (71403712379 : Int) * (5154838616708354102420761 : Int) = (5098490141502957839641 : Int) * 2270426967931 * 2270426967931 := rfl
  have hBridge6 : (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) = N3.frac (5098490141502957839641) (5154838616708354102420761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F03LogY ^ 2) = (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) := pow_two q11EdgeS003G029082F03LogY
  have hBridge8 : (q11EdgeS003G029082F03LogY ^ 2) = N3.frac (5098490141502957839641) (5154838616708354102420761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5098490141502957839641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5154838616708354102420761 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G029082F03LogY ^ 2) * q11EdgeS003G029082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082F03LogY ^ 2) * q11EdgeS003G029082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082F03LogY ^ 2) * q11EdgeS003G029082F03LogH6)) = q11EdgeS003G029082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F03LogY ^ 2) 5 0 q11EdgeS003G029082F03LogH6 q11EdgeS003G029082F03LogH5 q11EdgeS003G029082F03LogH6_exact hBridge32
theorem q11EdgeS003G029082F03LogH4_exact : hsum (q11EdgeS003G029082F03LogY ^ 2) 4 2 = q11EdgeS003G029082F03LogH4 := by
  have hBridge1 : q11EdgeS003G029082F03LogY = N3.frac (71403712379) (2270426967931) := rfl
  have hInt2 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71403712379 : Int) * (71403712379 : Int) * (5154838616708354102420761 : Int) = (5098490141502957839641 : Int) * 2270426967931 * 2270426967931 := rfl
  have hBridge6 : (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) = N3.frac (5098490141502957839641) (5154838616708354102420761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F03LogY ^ 2) = (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) := pow_two q11EdgeS003G029082F03LogY
  have hBridge8 : (q11EdgeS003G029082F03LogY ^ 2) = N3.frac (5098490141502957839641) (5154838616708354102420761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F03LogH4 = N3.frac (56749111195065421747185140) (510329023054127056139655339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56703224783791895126628371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5098490141502957839641 : Int) * (1 : Int) * (56703224783791895126628371 : Int) = (5098490141502957839641 : Int) * 5154838616708354102420761 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G029082F03LogY ^ 2) * q11EdgeS003G029082F03LogH5) = N3.frac (5098490141502957839641) (56703224783791895126628371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56703224783791895126628371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (510329023054127056139655339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56703224783791895126628371 + (5098490141502957839641 : Int) * 9) * (510329023054127056139655339 : Int) = (56749111195065421747185140 : Int) * 9 * 56703224783791895126628371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082F03LogY ^ 2) * q11EdgeS003G029082F03LogH5)) = N3.frac (56749111195065421747185140) (510329023054127056139655339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (510329023054127056139655339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (510329023054127056139655339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56749111195065421747185140 : Int) * 510329023054127056139655339 = (56749111195065421747185140 : Int) * 510329023054127056139655339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082F03LogY ^ 2) * q11EdgeS003G029082F03LogH5)) = q11EdgeS003G029082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F03LogY ^ 2) 4 1 q11EdgeS003G029082F03LogH5 q11EdgeS003G029082F03LogH4 q11EdgeS003G029082F03LogH5_exact hBridge32
theorem q11EdgeS003G029082F03LogH3_exact : hsum (q11EdgeS003G029082F03LogY ^ 2) 3 3 = q11EdgeS003G029082F03LogH3 := by
  have hBridge1 : q11EdgeS003G029082F03LogY = N3.frac (71403712379) (2270426967931) := rfl
  have hInt2 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71403712379 : Int) * (71403712379 : Int) * (5154838616708354102420761 : Int) = (5098490141502957839641 : Int) * 2270426967931 * 2270426967931 := rfl
  have hBridge6 : (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) = N3.frac (5098490141502957839641) (5154838616708354102420761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F03LogY ^ 2) = (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) := pow_two q11EdgeS003G029082F03LogY
  have hBridge8 : (q11EdgeS003G029082F03LogY ^ 2) = N3.frac (5098490141502957839641) (5154838616708354102420761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F03LogH3 = N3.frac (2632689098754231737560838980684130829139038905036159) (18414646286865234449567056741059302657606596686650853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F03LogH4 = N3.frac (56749111195065421747185140) (510329023054127056139655339) := rfl
  have hInt19 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (510329023054127056139655339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2630663755266462064223865248722757522515228098092979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5098490141502957839641 : Int) * (56749111195065421747185140 : Int) * (2630663755266462064223865248722757522515228098092979 : Int) = (289334783967096190996247423053329517687258134740 : Int) * 5154838616708354102420761 * 510329023054127056139655339 := rfl
  have hBridge23 : ((q11EdgeS003G029082F03LogY ^ 2) * q11EdgeS003G029082F03LogH4) = N3.frac (289334783967096190996247423053329517687258134740) (2630663755266462064223865248722757522515228098092979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2630663755266462064223865248722757522515228098092979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18414646286865234449567056741059302657606596686650853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2630663755266462064223865248722757522515228098092979 + (289334783967096190996247423053329517687258134740 : Int) * 7) * (18414646286865234449567056741059302657606596686650853 : Int) = (2632689098754231737560838980684130829139038905036159 : Int) * 7 * 2630663755266462064223865248722757522515228098092979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082F03LogY ^ 2) * q11EdgeS003G029082F03LogH4)) = N3.frac (2632689098754231737560838980684130829139038905036159) (18414646286865234449567056741059302657606596686650853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18414646286865234449567056741059302657606596686650853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18414646286865234449567056741059302657606596686650853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2632689098754231737560838980684130829139038905036159 : Int) * 18414646286865234449567056741059302657606596686650853 = (2632689098754231737560838980684130829139038905036159 : Int) * 18414646286865234449567056741059302657606596686650853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082F03LogY ^ 2) * q11EdgeS003G029082F03LogH4)) = q11EdgeS003G029082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F03LogY ^ 2) 3 2 q11EdgeS003G029082F03LogH4 q11EdgeS003G029082F03LogH3 q11EdgeS003G029082F03LogH4_exact hBridge32
theorem q11EdgeS003G029082F03LogH2_exact : hsum (q11EdgeS003G029082F03LogY ^ 2) 2 4 = q11EdgeS003G029082F03LogH2 := by
  have hBridge1 : q11EdgeS003G029082F03LogY = N3.frac (71403712379) (2270426967931) := rfl
  have hInt2 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71403712379 : Int) * (71403712379 : Int) * (5154838616708354102420761 : Int) = (5098490141502957839641 : Int) * 2270426967931 * 2270426967931 := rfl
  have hBridge6 : (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) = N3.frac (5098490141502957839641) (5154838616708354102420761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F03LogY ^ 2) = (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) := pow_two q11EdgeS003G029082F03LogY
  have hBridge8 : (q11EdgeS003G029082F03LogY ^ 2) = N3.frac (5098490141502957839641) (5154838616708354102420761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F03LogH2 = N3.frac (94991643489636218158037686483275029802872543442613345609553899871249048453728) (474622648962790071852249955500629228821461519804427281322526987964104527795665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F03LogH3 = N3.frac (2632689098754231737560838980684130829139038905036159) (18414646286865234449567056741059302657606596686650853) := rfl
  have hInt19 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18414646286865234449567056741059302657606596686650853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94924529792558014370449991100125845764292303960885456264505397592820905559133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5098490141502957839641 : Int) * (2632689098754231737560838980684130829139038905036159 : Int) * (94924529792558014370449991100125845764292303960885456264505397592820905559133 : Int) = (13422739415640757517539076629836807716047896345577869009700455685628578919 : Int) * 5154838616708354102420761 * 18414646286865234449567056741059302657606596686650853 := rfl
  have hBridge23 : ((q11EdgeS003G029082F03LogY ^ 2) * q11EdgeS003G029082F03LogH3) = N3.frac (13422739415640757517539076629836807716047896345577869009700455685628578919) (94924529792558014370449991100125845764292303960885456264505397592820905559133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94924529792558014370449991100125845764292303960885456264505397592820905559133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (474622648962790071852249955500629228821461519804427281322526987964104527795665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94924529792558014370449991100125845764292303960885456264505397592820905559133 + (13422739415640757517539076629836807716047896345577869009700455685628578919 : Int) * 5) * (474622648962790071852249955500629228821461519804427281322526987964104527795665 : Int) = (94991643489636218158037686483275029802872543442613345609553899871249048453728 : Int) * 5 * 94924529792558014370449991100125845764292303960885456264505397592820905559133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082F03LogY ^ 2) * q11EdgeS003G029082F03LogH3)) = N3.frac (94991643489636218158037686483275029802872543442613345609553899871249048453728) (474622648962790071852249955500629228821461519804427281322526987964104527795665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (474622648962790071852249955500629228821461519804427281322526987964104527795665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (474622648962790071852249955500629228821461519804427281322526987964104527795665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94991643489636218158037686483275029802872543442613345609553899871249048453728 : Int) * 474622648962790071852249955500629228821461519804427281322526987964104527795665 = (94991643489636218158037686483275029802872543442613345609553899871249048453728 : Int) * 474622648962790071852249955500629228821461519804427281322526987964104527795665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082F03LogY ^ 2) * q11EdgeS003G029082F03LogH3)) = q11EdgeS003G029082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F03LogY ^ 2) 2 3 q11EdgeS003G029082F03LogH3 q11EdgeS003G029082F03LogH2 q11EdgeS003G029082F03LogH3_exact hBridge32
theorem q11EdgeS003G029082F03LogH1_exact : hsum (q11EdgeS003G029082F03LogY ^ 2) 1 5 = q11EdgeS003G029082F03LogH1 := by
  have hBridge1 : q11EdgeS003G029082F03LogY = N3.frac (71403712379) (2270426967931) := rfl
  have hInt2 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71403712379 : Int) * (71403712379 : Int) * (5154838616708354102420761 : Int) = (5098490141502957839641 : Int) * 2270426967931 * 2270426967931 := rfl
  have hBridge6 : (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) = N3.frac (5098490141502957839641) (5154838616708354102420761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F03LogY ^ 2) = (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) := pow_two q11EdgeS003G029082F03LogY
  have hBridge8 : (q11EdgeS003G029082F03LogY ^ 2) = N3.frac (5098490141502957839641) (5154838616708354102420761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F03LogH1 = N3.frac (816018700370458243879080045905957072164615827574919739560419621682896669627387669486566513895653232003) (2446603159237803509979993810260573668357982733189089665662024941279483845988165148403236905787661801065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F03LogH2 = N3.frac (94991643489636218158037686483275029802872543442613345609553899871249048453728) (474622648962790071852249955500629228821461519804427281322526987964104527795665) := rfl
  have hInt19 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (474622648962790071852249955500629228821461519804427281322526987964104527795665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2446603159237803509979993810260573668357982733189089665662024941279483845988165148403236905787661801065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5098490141502957839641 : Int) * (94991643489636218158037686483275029802872543442613345609553899871249048453728 : Int) * (2446603159237803509979993810260573668357982733189089665662024941279483845988165148403236905787661801065 : Int) = (484313957857073885748775819099182711954916511889851006411307923068720964665953352154211966432631648 : Int) * 5154838616708354102420761 * 474622648962790071852249955500629228821461519804427281322526987964104527795665 := rfl
  have hBridge23 : ((q11EdgeS003G029082F03LogY ^ 2) * q11EdgeS003G029082F03LogH2) = N3.frac (484313957857073885748775819099182711954916511889851006411307923068720964665953352154211966432631648) (2446603159237803509979993810260573668357982733189089665662024941279483845988165148403236905787661801065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2446603159237803509979993810260573668357982733189089665662024941279483845988165148403236905787661801065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2446603159237803509979993810260573668357982733189089665662024941279483845988165148403236905787661801065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2446603159237803509979993810260573668357982733189089665662024941279483845988165148403236905787661801065 + (484313957857073885748775819099182711954916511889851006411307923068720964665953352154211966432631648 : Int) * 3) * (2446603159237803509979993810260573668357982733189089665662024941279483845988165148403236905787661801065 : Int) = (816018700370458243879080045905957072164615827574919739560419621682896669627387669486566513895653232003 : Int) * 3 * 2446603159237803509979993810260573668357982733189089665662024941279483845988165148403236905787661801065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082F03LogY ^ 2) * q11EdgeS003G029082F03LogH2)) = N3.frac (816018700370458243879080045905957072164615827574919739560419621682896669627387669486566513895653232003) (2446603159237803509979993810260573668357982733189089665662024941279483845988165148403236905787661801065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2446603159237803509979993810260573668357982733189089665662024941279483845988165148403236905787661801065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2446603159237803509979993810260573668357982733189089665662024941279483845988165148403236905787661801065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (816018700370458243879080045905957072164615827574919739560419621682896669627387669486566513895653232003 : Int) * 2446603159237803509979993810260573668357982733189089665662024941279483845988165148403236905787661801065 = (816018700370458243879080045905957072164615827574919739560419621682896669627387669486566513895653232003 : Int) * 2446603159237803509979993810260573668357982733189089665662024941279483845988165148403236905787661801065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082F03LogY ^ 2) * q11EdgeS003G029082F03LogH2)) = q11EdgeS003G029082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F03LogY ^ 2) 1 4 q11EdgeS003G029082F03LogH2 q11EdgeS003G029082F03LogH1 q11EdgeS003G029082F03LogH2_exact hBridge32
theorem q11EdgeS003G029082F03LogH0_exact : hsum (q11EdgeS003G029082F03LogY ^ 2) 0 6 = q11EdgeS003G029082F03LogH0 := by
  have hBridge1 : q11EdgeS003G029082F03LogY = N3.frac (71403712379) (2270426967931) := rfl
  have hInt2 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (71403712379 : Int) * (71403712379 : Int) * (5154838616708354102420761 : Int) = (5098490141502957839641 : Int) * 2270426967931 * 2270426967931 := rfl
  have hBridge6 : (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) = N3.frac (5098490141502957839641) (5154838616708354102420761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F03LogY ^ 2) = (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) := pow_two q11EdgeS003G029082F03LogY
  have hBridge8 : (q11EdgeS003G029082F03LogY ^ 2) = N3.frac (5098490141502957839641) (5154838616708354102420761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F03LogH0 = N3.frac (12616004908298808882513620627595486134417009817959569834155946635282750720957571199446703320703020009513365759068114793951141388) (12611844444999688045106905982220566164059885927357958149212771751179494247443241173040526270197290916777744067529223085707910465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F03LogH1 = N3.frac (816018700370458243879080045905957072164615827574919739560419621682896669627387669486566513895653232003) (2446603159237803509979993810260573668357982733189089665662024941279483845988165148403236905787661801065) := rfl
  have hInt19 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2446603159237803509979993810260573668357982733189089665662024941279483845988165148403236905787661801065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12611844444999688045106905982220566164059885927357958149212771751179494247443241173040526270197290916777744067529223085707910465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5098490141502957839641 : Int) * (816018700370458243879080045905957072164615827574919739560419621682896669627387669486566513895653232003 : Int) * (12611844444999688045106905982220566164059885927357958149212771751179494247443241173040526270197290916777744067529223085707910465 : Int) = (4160463299120837406714645374919970357123890601611684943174884103256473514330026406177050505729092735621691538891708243230923 : Int) * 5154838616708354102420761 * 2446603159237803509979993810260573668357982733189089665662024941279483845988165148403236905787661801065 := rfl
  have hBridge23 : ((q11EdgeS003G029082F03LogY ^ 2) * q11EdgeS003G029082F03LogH1) = N3.frac (4160463299120837406714645374919970357123890601611684943174884103256473514330026406177050505729092735621691538891708243230923) (12611844444999688045106905982220566164059885927357958149212771751179494247443241173040526270197290916777744067529223085707910465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12611844444999688045106905982220566164059885927357958149212771751179494247443241173040526270197290916777744067529223085707910465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12611844444999688045106905982220566164059885927357958149212771751179494247443241173040526270197290916777744067529223085707910465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12611844444999688045106905982220566164059885927357958149212771751179494247443241173040526270197290916777744067529223085707910465 + (4160463299120837406714645374919970357123890601611684943174884103256473514330026406177050505729092735621691538891708243230923 : Int) * 1) * (12611844444999688045106905982220566164059885927357958149212771751179494247443241173040526270197290916777744067529223085707910465 : Int) = (12616004908298808882513620627595486134417009817959569834155946635282750720957571199446703320703020009513365759068114793951141388 : Int) * 1 * 12611844444999688045106905982220566164059885927357958149212771751179494247443241173040526270197290916777744067529223085707910465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082F03LogY ^ 2) * q11EdgeS003G029082F03LogH1)) = N3.frac (12616004908298808882513620627595486134417009817959569834155946635282750720957571199446703320703020009513365759068114793951141388) (12611844444999688045106905982220566164059885927357958149212771751179494247443241173040526270197290916777744067529223085707910465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12611844444999688045106905982220566164059885927357958149212771751179494247443241173040526270197290916777744067529223085707910465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12611844444999688045106905982220566164059885927357958149212771751179494247443241173040526270197290916777744067529223085707910465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12616004908298808882513620627595486134417009817959569834155946635282750720957571199446703320703020009513365759068114793951141388 : Int) * 12611844444999688045106905982220566164059885927357958149212771751179494247443241173040526270197290916777744067529223085707910465 = (12616004908298808882513620627595486134417009817959569834155946635282750720957571199446703320703020009513365759068114793951141388 : Int) * 12611844444999688045106905982220566164059885927357958149212771751179494247443241173040526270197290916777744067529223085707910465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082F03LogY ^ 2) * q11EdgeS003G029082F03LogH1)) = q11EdgeS003G029082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F03LogY ^ 2) 0 5 q11EdgeS003G029082F03LogH1 q11EdgeS003G029082F03LogH0 q11EdgeS003G029082F03LogH1_exact hBridge32
theorem q11EdgeS003G029082F03LogP0_exact : (q11EdgeS003G029082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G029082F03LogP0 := by
  have hBridge1 : q11EdgeS003G029082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G029082F03LogP1_exact : (q11EdgeS003G029082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G029082F03LogP1 := by
  have hBridge1 : q11EdgeS003G029082F03LogP1 = N3.frac (5098490141502957839641) (5154838616708354102420761) := rfl
  have hBridge2 : q11EdgeS003G029082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082F03LogY = N3.frac (71403712379) (2270426967931) := rfl
  have hInt4 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (71403712379 : Int) * (71403712379 : Int) * (5154838616708354102420761 : Int) = (5098490141502957839641 : Int) * 2270426967931 * 2270426967931 := rfl
  have hBridge8 : (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) = N3.frac (5098490141502957839641) (5154838616708354102420761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F03LogY ^ 2) = (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) := pow_two q11EdgeS003G029082F03LogY
  have hBridge10 : (q11EdgeS003G029082F03LogY ^ 2) = N3.frac (5098490141502957839641) (5154838616708354102420761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5098490141502957839641 : Int) * (5154838616708354102420761 : Int) = (5098490141502957839641 : Int) * 1 * 5154838616708354102420761 := rfl
  have hBridge15 : (q11EdgeS003G029082F03LogP0 * (q11EdgeS003G029082F03LogY ^ 2)) = N3.frac (5098490141502957839641) (5154838616708354102420761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5098490141502957839641 : Int) * 5154838616708354102420761 = (5098490141502957839641 : Int) * 5154838616708354102420761 := rfl
  have hBridge19 : (q11EdgeS003G029082F03LogP0 * (q11EdgeS003G029082F03LogY ^ 2)) = q11EdgeS003G029082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F03LogY ^ 2) 0 q11EdgeS003G029082F03LogP0 q11EdgeS003G029082F03LogP1 q11EdgeS003G029082F03LogP0_exact hBridge19
theorem q11EdgeS003G029082F03LogP2_exact : (q11EdgeS003G029082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G029082F03LogP2 := by
  have hBridge1 : q11EdgeS003G029082F03LogP2 = N3.frac (25994601723002851054749561547218341871008881) (26572361164307697618422881300229873964800283819121) := rfl
  have hBridge2 : q11EdgeS003G029082F03LogP1 = N3.frac (5098490141502957839641) (5154838616708354102420761) := rfl
  have hBridge3 : q11EdgeS003G029082F03LogY = N3.frac (71403712379) (2270426967931) := rfl
  have hInt4 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (71403712379 : Int) * (71403712379 : Int) * (5154838616708354102420761 : Int) = (5098490141502957839641 : Int) * 2270426967931 * 2270426967931 := rfl
  have hBridge8 : (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) = N3.frac (5098490141502957839641) (5154838616708354102420761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F03LogY ^ 2) = (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) := pow_two q11EdgeS003G029082F03LogY
  have hBridge10 : (q11EdgeS003G029082F03LogY ^ 2) = N3.frac (5098490141502957839641) (5154838616708354102420761) := hBridge9.trans hBridge8
  have hInt11 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26572361164307697618422881300229873964800283819121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5098490141502957839641 : Int) * (5098490141502957839641 : Int) * (26572361164307697618422881300229873964800283819121 : Int) = (25994601723002851054749561547218341871008881 : Int) * 5154838616708354102420761 * 5154838616708354102420761 := rfl
  have hBridge15 : (q11EdgeS003G029082F03LogP1 * (q11EdgeS003G029082F03LogY ^ 2)) = N3.frac (25994601723002851054749561547218341871008881) (26572361164307697618422881300229873964800283819121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26572361164307697618422881300229873964800283819121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26572361164307697618422881300229873964800283819121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25994601723002851054749561547218341871008881 : Int) * 26572361164307697618422881300229873964800283819121 = (25994601723002851054749561547218341871008881 : Int) * 26572361164307697618422881300229873964800283819121 := rfl
  have hBridge19 : (q11EdgeS003G029082F03LogP1 * (q11EdgeS003G029082F03LogY ^ 2)) = q11EdgeS003G029082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F03LogY ^ 2) 1 q11EdgeS003G029082F03LogP1 q11EdgeS003G029082F03LogP2 q11EdgeS003G029082F03LogP1_exact hBridge19
theorem q11EdgeS003G029082F03LogP3_exact : (q11EdgeS003G029082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G029082F03LogP3 := by
  have hBridge1 : q11EdgeS003G029082F03LogP3 = N3.frac (132533220617025837742461821034345959691787176142315021676884851721) (136976233466894681631240968398449993887867682483240196629877918604359171081) := rfl
  have hBridge2 : q11EdgeS003G029082F03LogP2 = N3.frac (25994601723002851054749561547218341871008881) (26572361164307697618422881300229873964800283819121) := rfl
  have hBridge3 : q11EdgeS003G029082F03LogY = N3.frac (71403712379) (2270426967931) := rfl
  have hInt4 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (71403712379 : Int) * (71403712379 : Int) * (5154838616708354102420761 : Int) = (5098490141502957839641 : Int) * 2270426967931 * 2270426967931 := rfl
  have hBridge8 : (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) = N3.frac (5098490141502957839641) (5154838616708354102420761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F03LogY ^ 2) = (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) := pow_two q11EdgeS003G029082F03LogY
  have hBridge10 : (q11EdgeS003G029082F03LogY ^ 2) = N3.frac (5098490141502957839641) (5154838616708354102420761) := hBridge9.trans hBridge8
  have hInt11 : (26572361164307697618422881300229873964800283819121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (136976233466894681631240968398449993887867682483240196629877918604359171081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25994601723002851054749561547218341871008881 : Int) * (5098490141502957839641 : Int) * (136976233466894681631240968398449993887867682483240196629877918604359171081 : Int) = (132533220617025837742461821034345959691787176142315021676884851721 : Int) * 26572361164307697618422881300229873964800283819121 * 5154838616708354102420761 := rfl
  have hBridge15 : (q11EdgeS003G029082F03LogP2 * (q11EdgeS003G029082F03LogY ^ 2)) = N3.frac (132533220617025837742461821034345959691787176142315021676884851721) (136976233466894681631240968398449993887867682483240196629877918604359171081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136976233466894681631240968398449993887867682483240196629877918604359171081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136976233466894681631240968398449993887867682483240196629877918604359171081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132533220617025837742461821034345959691787176142315021676884851721 : Int) * 136976233466894681631240968398449993887867682483240196629877918604359171081 = (132533220617025837742461821034345959691787176142315021676884851721 : Int) * 136976233466894681631240968398449993887867682483240196629877918604359171081 := rfl
  have hBridge19 : (q11EdgeS003G029082F03LogP2 * (q11EdgeS003G029082F03LogY ^ 2)) = q11EdgeS003G029082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F03LogY ^ 2) 2 q11EdgeS003G029082F03LogP2 q11EdgeS003G029082F03LogP3 q11EdgeS003G029082F03LogP2_exact hBridge19
theorem q11EdgeS003G029082F03LogP4_exact : (q11EdgeS003G029082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G029082F03LogP4 := by
  have hBridge1 : q11EdgeS003G029082F03LogP4 = N3.frac (675719318737542792794410647986146095912117732179801695258685403758833472829312780872161) (706090377846407939388165601806803367491481308279679557189617587670846708798893260722434893445212641) := rfl
  have hBridge2 : q11EdgeS003G029082F03LogP3 = N3.frac (132533220617025837742461821034345959691787176142315021676884851721) (136976233466894681631240968398449993887867682483240196629877918604359171081) := rfl
  have hBridge3 : q11EdgeS003G029082F03LogY = N3.frac (71403712379) (2270426967931) := rfl
  have hInt4 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (71403712379 : Int) * (71403712379 : Int) * (5154838616708354102420761 : Int) = (5098490141502957839641 : Int) * 2270426967931 * 2270426967931 := rfl
  have hBridge8 : (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) = N3.frac (5098490141502957839641) (5154838616708354102420761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F03LogY ^ 2) = (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) := pow_two q11EdgeS003G029082F03LogY
  have hBridge10 : (q11EdgeS003G029082F03LogY ^ 2) = N3.frac (5098490141502957839641) (5154838616708354102420761) := hBridge9.trans hBridge8
  have hInt11 : (136976233466894681631240968398449993887867682483240196629877918604359171081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (706090377846407939388165601806803367491481308279679557189617587670846708798893260722434893445212641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132533220617025837742461821034345959691787176142315021676884851721 : Int) * (5098490141502957839641 : Int) * (706090377846407939388165601806803367491481308279679557189617587670846708798893260722434893445212641 : Int) = (675719318737542792794410647986146095912117732179801695258685403758833472829312780872161 : Int) * 136976233466894681631240968398449993887867682483240196629877918604359171081 * 5154838616708354102420761 := rfl
  have hBridge15 : (q11EdgeS003G029082F03LogP3 * (q11EdgeS003G029082F03LogY ^ 2)) = N3.frac (675719318737542792794410647986146095912117732179801695258685403758833472829312780872161) (706090377846407939388165601806803367491481308279679557189617587670846708798893260722434893445212641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (706090377846407939388165601806803367491481308279679557189617587670846708798893260722434893445212641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (706090377846407939388165601806803367491481308279679557189617587670846708798893260722434893445212641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (675719318737542792794410647986146095912117732179801695258685403758833472829312780872161 : Int) * 706090377846407939388165601806803367491481308279679557189617587670846708798893260722434893445212641 = (675719318737542792794410647986146095912117732179801695258685403758833472829312780872161 : Int) * 706090377846407939388165601806803367491481308279679557189617587670846708798893260722434893445212641 := rfl
  have hBridge19 : (q11EdgeS003G029082F03LogP3 * (q11EdgeS003G029082F03LogY ^ 2)) = q11EdgeS003G029082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F03LogY ^ 2) 3 q11EdgeS003G029082F03LogP3 q11EdgeS003G029082F03LogP4 q11EdgeS003G029082F03LogP3_exact hBridge19
theorem q11EdgeS003G029082F03LogP5_exact : (q11EdgeS003G029082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G029082F03LogP5 := by
  have hBridge1 : q11EdgeS003G029082F03LogP5 = N3.frac (3445148285006456824383831343207453855564491627647362498581895262108114646197245293546514868070833124359134201) (3639781946608856578674431740900596295543978622614129335992141919532321572133691536231032112611050769632826570715504498039801) := rfl
  have hBridge2 : q11EdgeS003G029082F03LogP4 = N3.frac (675719318737542792794410647986146095912117732179801695258685403758833472829312780872161) (706090377846407939388165601806803367491481308279679557189617587670846708798893260722434893445212641) := rfl
  have hBridge3 : q11EdgeS003G029082F03LogY = N3.frac (71403712379) (2270426967931) := rfl
  have hInt4 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (71403712379 : Int) * (71403712379 : Int) * (5154838616708354102420761 : Int) = (5098490141502957839641 : Int) * 2270426967931 * 2270426967931 := rfl
  have hBridge8 : (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) = N3.frac (5098490141502957839641) (5154838616708354102420761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F03LogY ^ 2) = (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) := pow_two q11EdgeS003G029082F03LogY
  have hBridge10 : (q11EdgeS003G029082F03LogY ^ 2) = N3.frac (5098490141502957839641) (5154838616708354102420761) := hBridge9.trans hBridge8
  have hInt11 : (706090377846407939388165601806803367491481308279679557189617587670846708798893260722434893445212641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3639781946608856578674431740900596295543978622614129335992141919532321572133691536231032112611050769632826570715504498039801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (675719318737542792794410647986146095912117732179801695258685403758833472829312780872161 : Int) * (5098490141502957839641 : Int) * (3639781946608856578674431740900596295543978622614129335992141919532321572133691536231032112611050769632826570715504498039801 : Int) = (3445148285006456824383831343207453855564491627647362498581895262108114646197245293546514868070833124359134201 : Int) * 706090377846407939388165601806803367491481308279679557189617587670846708798893260722434893445212641 * 5154838616708354102420761 := rfl
  have hBridge15 : (q11EdgeS003G029082F03LogP4 * (q11EdgeS003G029082F03LogY ^ 2)) = N3.frac (3445148285006456824383831343207453855564491627647362498581895262108114646197245293546514868070833124359134201) (3639781946608856578674431740900596295543978622614129335992141919532321572133691536231032112611050769632826570715504498039801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3639781946608856578674431740900596295543978622614129335992141919532321572133691536231032112611050769632826570715504498039801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3639781946608856578674431740900596295543978622614129335992141919532321572133691536231032112611050769632826570715504498039801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3445148285006456824383831343207453855564491627647362498581895262108114646197245293546514868070833124359134201 : Int) * 3639781946608856578674431740900596295543978622614129335992141919532321572133691536231032112611050769632826570715504498039801 = (3445148285006456824383831343207453855564491627647362498581895262108114646197245293546514868070833124359134201 : Int) * 3639781946608856578674431740900596295543978622614129335992141919532321572133691536231032112611050769632826570715504498039801 := rfl
  have hBridge19 : (q11EdgeS003G029082F03LogP4 * (q11EdgeS003G029082F03LogY ^ 2)) = q11EdgeS003G029082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F03LogY ^ 2) 4 q11EdgeS003G029082F03LogP4 q11EdgeS003G029082F03LogP5 q11EdgeS003G029082F03LogP4_exact hBridge19
theorem q11EdgeS003G029082F03LogP6_exact : (q11EdgeS003G029082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G029082F03LogP6 := by
  have hBridge1 : q11EdgeS003G029082F03LogP6 = N3.frac (17565054567121242579132876179278023943658122764120033479264868704611183366879589060332474528576568371390865024685104771360156661841) (18762488534777238613154009668521308950782220864057462145029140306895889542172846179004415880727982496777683593889145404519660926662186385713426708561) := rfl
  have hBridge2 : q11EdgeS003G029082F03LogP5 = N3.frac (3445148285006456824383831343207453855564491627647362498581895262108114646197245293546514868070833124359134201) (3639781946608856578674431740900596295543978622614129335992141919532321572133691536231032112611050769632826570715504498039801) := rfl
  have hBridge3 : q11EdgeS003G029082F03LogY = N3.frac (71403712379) (2270426967931) := rfl
  have hInt4 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (71403712379 : Int) * (71403712379 : Int) * (5154838616708354102420761 : Int) = (5098490141502957839641 : Int) * 2270426967931 * 2270426967931 := rfl
  have hBridge8 : (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) = N3.frac (5098490141502957839641) (5154838616708354102420761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F03LogY ^ 2) = (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) := pow_two q11EdgeS003G029082F03LogY
  have hBridge10 : (q11EdgeS003G029082F03LogY ^ 2) = N3.frac (5098490141502957839641) (5154838616708354102420761) := hBridge9.trans hBridge8
  have hInt11 : (3639781946608856578674431740900596295543978622614129335992141919532321572133691536231032112611050769632826570715504498039801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18762488534777238613154009668521308950782220864057462145029140306895889542172846179004415880727982496777683593889145404519660926662186385713426708561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3445148285006456824383831343207453855564491627647362498581895262108114646197245293546514868070833124359134201 : Int) * (5098490141502957839641 : Int) * (18762488534777238613154009668521308950782220864057462145029140306895889542172846179004415880727982496777683593889145404519660926662186385713426708561 : Int) = (17565054567121242579132876179278023943658122764120033479264868704611183366879589060332474528576568371390865024685104771360156661841 : Int) * 3639781946608856578674431740900596295543978622614129335992141919532321572133691536231032112611050769632826570715504498039801 * 5154838616708354102420761 := rfl
  have hBridge15 : (q11EdgeS003G029082F03LogP5 * (q11EdgeS003G029082F03LogY ^ 2)) = N3.frac (17565054567121242579132876179278023943658122764120033479264868704611183366879589060332474528576568371390865024685104771360156661841) (18762488534777238613154009668521308950782220864057462145029140306895889542172846179004415880727982496777683593889145404519660926662186385713426708561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18762488534777238613154009668521308950782220864057462145029140306895889542172846179004415880727982496777683593889145404519660926662186385713426708561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18762488534777238613154009668521308950782220864057462145029140306895889542172846179004415880727982496777683593889145404519660926662186385713426708561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17565054567121242579132876179278023943658122764120033479264868704611183366879589060332474528576568371390865024685104771360156661841 : Int) * 18762488534777238613154009668521308950782220864057462145029140306895889542172846179004415880727982496777683593889145404519660926662186385713426708561 = (17565054567121242579132876179278023943658122764120033479264868704611183366879589060332474528576568371390865024685104771360156661841 : Int) * 18762488534777238613154009668521308950782220864057462145029140306895889542172846179004415880727982496777683593889145404519660926662186385713426708561 := rfl
  have hBridge19 : (q11EdgeS003G029082F03LogP5 * (q11EdgeS003G029082F03LogY ^ 2)) = q11EdgeS003G029082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F03LogY ^ 2) 5 q11EdgeS003G029082F03LogP5 q11EdgeS003G029082F03LogP6 q11EdgeS003G029082F03LogP5_exact hBridge19
def q11EdgeS003G029082F03LogPositive : QI := ⟨((3879797842037 : Rat) / 1099511627776), ((3879797842039 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G029082F03LogPositive_exact : logPos q11EdgeS003G029082F03LogArgument q11EdgeS003G029082F03LogK = q11EdgeS003G029082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G029082F03LogArgument q11EdgeS003G029082F03LogK q11EdgeS003G029082F03LogDown q11EdgeS003G029082F03LogUp q11EdgeS003G029082F03LogY q11EdgeS003G029082F03LogH0 q11EdgeS003G029082F03LogP6 q11EdgeS003G029082F03LogPositive
    q11EdgeS003G029082F03LogDown_exact q11EdgeS003G029082F03LogUp_exact q11EdgeS003G029082F03LogY_exact q11EdgeS003G029082F03LogH0_exact q11EdgeS003G029082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F03LogDown = N3.frac (1170915340155) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G029082F03LogUp = N3.frac (292728835039) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G029082F03LogY = N3.frac (71403712379) (2270426967931) := rfl
  have hBridge7 : q11EdgeS003G029082F03LogH0 = N3.frac (12616004908298808882513620627595486134417009817959569834155946635282750720957571199446703320703020009513365759068114793951141388) (12611844444999688045106905982220566164059885927357958149212771751179494247443241173040526270197290916777744067529223085707910465) := rfl
  have hBridge8 : q11EdgeS003G029082F03LogP6 = N3.frac (17565054567121242579132876179278023943658122764120033479264868704611183366879589060332474528576568371390865024685104771360156661841) (18762488534777238613154009668521308950782220864057462145029140306895889542172846179004415880727982496777683593889145404519660926662186385713426708561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1170915340155 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1170915340154 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G029082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2270426967931 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2270426967930 rfl
  have hInt15 : (0 : Int) * 2270426967931 ≤ (71403712379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71403712379 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G029082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12611844444999688045106905982220566164059885927357958149212771751179494247443241173040526270197290916777744067529223085707910465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28634271743278067222492941309961725430336658311157065042400345841610828297164614705525581759828587665350020719862696881219898897751574297915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71403712379 : Int) * (12616004908298808882513620627595486134417009817959569834155946635282750720957571199446703320703020009513365759068114793951141388 : Int) * (28634271743278067222492941309961725430336658311157065042400345841610828297164614705525581759828587665350020719862696881219898897751574297915 : Int) = (900829585844220419635292969842749562300594701886804273088635943778202345819209301387706447851222636835974212416726679817042148647514842052 : Int) * 2270426967931 * 12611844444999688045106905982220566164059885927357958149212771751179494247443241173040526270197290916777744067529223085707910465 := rfl
  have hBridge21 : (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogH0) = N3.frac (900829585844220419635292969842749562300594701886804273088635943778202345819209301387706447851222636835974212416726679817042148647514842052) (28634271743278067222492941309961725430336658311157065042400345841610828297164614705525581759828587665350020719862696881219898897751574297915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (28634271743278067222492941309961725430336658311157065042400345841610828297164614705525581759828587665350020719862696881219898897751574297915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28634271743278067222492941309961725430336658311157065042400345841610828297164614705525581759828587665350020719862696881219898897751574297915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (900829585844220419635292969842749562300594701886804273088635943778202345819209301387706447851222636835974212416726679817042148647514842052 : Int) * (28634271743278067222492941309961725430336658311157065042400345841610828297164614705525581759828587665350020719862696881219898897751574297915 : Int) = (1801659171688440839270585939685499124601189403773608546177271887556404691638418602775412895702445273671948424833453359634084297295029684104 : Int) * 1 * 28634271743278067222492941309961725430336658311157065042400345841610828297164614705525581759828587665350020719862696881219898897751574297915 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogH0)) = N3.frac (1801659171688440839270585939685499124601189403773608546177271887556404691638418602775412895702445273671948424833453359634084297295029684104) (28634271743278067222492941309961725430336658311157065042400345841610828297164614705525581759828587665350020719862696881219898897751574297915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (18762488534777238613154009668521308950782220864057462145029140306895889542172846179004415880727982496777683593889145404519660926662186385713426708561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (42598859954854436710976153624435893857387768627084350716093322410625213303722586903717454820340978237145795139859415560916356221197841592026523058194144430157291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71403712379 : Int) * (17565054567121242579132876179278023943658122764120033479264868704611183366879589060332474528576568371390865024685104771360156661841 : Int) * (42598859954854436710976153624435893857387768627084350716093322410625213303722586903717454820340978237145795139859415560916356221197841592026523058194144430157291 : Int) = (1254210104232165555141492037928188461548439898956299331585279345343255248155499011989694889351824904269621778410625956139681182902475528629739 : Int) * 2270426967931 * 18762488534777238613154009668521308950782220864057462145029140306895889542172846179004415880727982496777683593889145404519660926662186385713426708561 := rfl
  have hBridge31 : (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogP6) = N3.frac (1254210104232165555141492037928188461548439898956299331585279345343255248155499011989694889351824904269621778410625956139681182902475528629739) (42598859954854436710976153624435893857387768627084350716093322410625213303722586903717454820340978237145795139859415560916356221197841592026523058194144430157291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2270426967931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (71403712379 : Int) * (71403712379 : Int) * (5154838616708354102420761 : Int) = (5098490141502957839641 : Int) * 2270426967931 * 2270426967931 := rfl
  have hBridge36 : (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) = N3.frac (5098490141502957839641) (5154838616708354102420761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G029082F03LogY ^ 2) = (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogY) := pow_two q11EdgeS003G029082F03LogY
  have hBridge38 : (q11EdgeS003G029082F03LogY ^ 2) = N3.frac (5098490141502957839641) (5154838616708354102420761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5154838616708354102420761 - (5098490141502957839641 : Int) * 1) * (5154838616708354102420761 : Int) = (5149740126566851144581120 : Int) * 1 * 5154838616708354102420761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G029082F03LogY ^ 2)) = N3.frac (5149740126566851144581120) (5154838616708354102420761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (42598859954854436710976153624435893857387768627084350716093322410625213303722586903717454820340978237145795139859415560916356221197841592026523058194144430157291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5154838616708354102420761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (42556726750758557940352457237029055616337970477391664152419821500019382724893881147153529769199905576236956932262012297073375605825626423957425744105486124318720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5149740126566851144581120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1254210104232165555141492037928188461548439898956299331585279345343255248155499011989694889351824904269621778410625956139681182902475528629739 : Int) * 5154838616708354102420761 * (42556726750758557940352457237029055616337970477391664152419821500019382724893881147153529769199905576236956932262012297073375605825626423957425744105486124318720 : Int) = (1254210104232165555141492037928188461548439898956299331585279345343255248155499011989694889351824904269621778410625956139681182902475528629739 : Int) * 42598859954854436710976153624435893857387768627084350716093322410625213303722586903717454820340978237145795139859415560916356221197841592026523058194144430157291 * (5149740126566851144581120 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogP6) / ((1 : Rat) - (q11EdgeS003G029082F03LogY ^ 2))) = N3.frac (1254210104232165555141492037928188461548439898956299331585279345343255248155499011989694889351824904269621778410625956139681182902475528629739) (42556726750758557940352457237029055616337970477391664152419821500019382724893881147153529769199905576236956932262012297073375605825626423957425744105486124318720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (42556726750758557940352457237029055616337970477391664152419821500019382724893881147153529769199905576236956932262012297073375605825626423957425744105486124318720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (21278363375379278970176228618514527808168985238695832076209910750009691362446940573576764884599952788118478466131006148536687802912813211978712872052743062159360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1254210104232165555141492037928188461548439898956299331585279345343255248155499011989694889351824904269621778410625956139681182902475528629739 : Int) * (21278363375379278970176228618514527808168985238695832076209910750009691362446940573576764884599952788118478466131006148536687802912813211978712872052743062159360 : Int) = (1254210104232165555141492037928188461548439898956299331585279345343255248155499011989694889351824904269621778410625956139681182902475528629739 : Int) * 1 * 42556726750758557940352457237029055616337970477391664152419821500019382724893881147153529769199905576236956932262012297073375605825626423957425744105486124318720 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogP6) / ((1 : Rat) - (q11EdgeS003G029082F03LogY ^ 2)))) = N3.frac (1254210104232165555141492037928188461548439898956299331585279345343255248155499011989694889351824904269621778410625956139681182902475528629739) (21278363375379278970176228618514527808168985238695832076209910750009691362446940573576764884599952788118478466131006148536687802912813211978712872052743062159360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G029082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G029082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G029082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G029082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((292728835039 : Int) * 1099511627776 - (1170915340155 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G029082F03LogUp - q11EdgeS003G029082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1170915340155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1170915340155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1170915340155 : Int) = (1 : Int) * 1099511627776 * (1170915340155 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G029082F03LogUp - q11EdgeS003G029082F03LogDown) / q11EdgeS003G029082F03LogDown) = N3.frac (1) (1170915340155) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (28634271743278067222492941309961725430336658311157065042400345841610828297164614705525581759828587665350020719862696881219898897751574297915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (21278363375379278970176228618514527808168985238695832076209910750009691362446940573576764884599952788118478466131006148536687802912813211978712872052743062159360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (40622330080269532579427345544436825815595335455692043054582556886382138055580522913192005688781728050044367980795557192660949441924461586504815483009782209576960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1801659171688440839270585939685499124601189403773608546177271887556404691638418602775412895702445273671948424833453359634084297295029684104 : Int) * 21278363375379278970176228618514527808168985238695832076209910750009691362446940573576764884599952788118478466131006148536687802912813211978712872052743062159360 - (1254210104232165555141492037928188461548439898956299331585279345343255248155499011989694889351824904269621778410625956139681182902475528629739 : Int) * 28634271743278067222492941309961725430336658311157065042400345841610828297164614705525581759828587665350020719862696881219898897751574297915) * (40622330080269532579427345544436825815595335455692043054582556886382138055580522913192005688781728050044367980795557192660949441924461586504815483009782209576960 : Int) = (2555943947890126588235218248476408228965300847756981190113753045874244009794478981252788594831451631544085484762568895159988257211991809974701186882160675371467 : Int) * 28634271743278067222492941309961725430336658311157065042400345841610828297164614705525581759828587665350020719862696881219898897751574297915 * 21278363375379278970176228618514527808168985238695832076209910750009691362446940573576764884599952788118478466131006148536687802912813211978712872052743062159360 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogP6) / ((1 : Rat) - (q11EdgeS003G029082F03LogY ^ 2))))) = N3.frac (2555943947890126588235218248476408228965300847756981190113753045874244009794478981252788594831451631544085484762568895159988257211991809974701186882160675371467) (40622330080269532579427345544436825815595335455692043054582556886382138055580522913192005688781728050044367980795557192660949441924461586504815483009782209576960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G029082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (40622330080269532579427345544436825815595335455692043054582556886382138055580522913192005688781728050044367980795557192660949441924461586504815483009782209576960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (774809457402601863468691740883575931846529683221665249911929261901514779197321375144806016708025513649833068481360572674960125769128066759201345119662899200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2555943947890126588235218248476408228965300847756981190113753045874244009794478981252788594831451631544085484762568895159988257211991809974701186882160675371467 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 40622330080269532579427345544436825815595335455692043054582556886382138055580522913192005688781728050044367980795557192660949441924461586504815483009782209576960) * (774809457402601863468691740883575931846529683221665249911929261901514779197321375144806016708025513649833068481360572674960125769128066759201345119662899200000000000000000000 : Int) = (2734035716294508805373312387051834037549478694547769005350554250166256316477915661209967413604284154535262923858765611003725742273175039341970945438534756016839697146621018207 : Int) * 40622330080269532579427345544436825815595335455692043054582556886382138055580522913192005688781728050044367980795557192660949441924461586504815483009782209576960 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogP6) / ((1 : Rat) - (q11EdgeS003G029082F03LogY ^ 2))))) + ((q11EdgeS003G029082F03LogK : Rat) * L2.lo)) = N3.frac (2734035716294508805373312387051834037549478694547769005350554250166256316477915661209967413604284154535262923858765611003725742273175039341970945438534756016839697146621018207) (774809457402601863468691740883575931846529683221665249911929261901514779197321375144806016708025513649833068481360572674960125769128066759201345119662899200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (28634271743278067222492941309961725430336658311157065042400345841610828297164614705525581759828587665350020719862696881219898897751574297915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (21278363375379278970176228618514527808168985238695832076209910750009691362446940573576764884599952788118478466131006148536687802912813211978712872052743062159360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (89369126176592971674740160197761016794309738002522494720081625150040703722277150409022412515319801710097609557750225823854088772233815490310594062621520861069312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1801659171688440839270585939685499124601189403773608546177271887556404691638418602775412895702445273671948424833453359634084297295029684104 : Int) * 21278363375379278970176228618514527808168985238695832076209910750009691362446940573576764884599952788118478466131006148536687802912813211978712872052743062159360 + (1254210104232165555141492037928188461548439898956299331585279345343255248155499011989694889351824904269621778410625956139681182902475528629739 : Int) * 28634271743278067222492941309961725430336658311157065042400345841610828297164614705525581759828587665350020719862696881219898897751574297915) * (89369126176592971674740160197761016794309738002522494720081625150040703722277150409022412515319801710097609557750225823854088772233815490310594062621520861069312 : Int) = (5623076685358278504652845022198288766912194983662141695257151852156251206864200259639478993135385290110425137032980765216797104515640013517664547521547926307035 : Int) * 28634271743278067222492941309961725430336658311157065042400345841610828297164614705525581759828587665350020719862696881219898897751574297915 * 21278363375379278970176228618514527808168985238695832076209910750009691362446940573576764884599952788118478466131006148536687802912813211978712872052743062159360 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogP6) / ((1 : Rat) - (q11EdgeS003G029082F03LogY ^ 2))))) = N3.frac (5623076685358278504652845022198288766912194983662141695257151852156251206864200259639478993135385290110425137032980765216797104515640013517664547521547926307035) (89369126176592971674740160197761016794309738002522494720081625150040703722277150409022412515319801710097609557750225823854088772233815490310594062621520861069312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (89369126176592971674740160197761016794309738002522494720081625150040703722277150409022412515319801710097609557750225823854088772233815490310594062621520861069312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1170915340155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (40622330080269532579427345544436825815595335455692043054582556886382138055580522913192005688781728050044367980795557192660949441924461586504815483009782209576960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5623076685358278504652845022198288766912194983662141695257151852156251206864200259639478993135385290110425137032980765216797104515640013517664547521547926307035 : Int) * 1170915340155 + (1 : Int) * 89369126176592971674740160197761016794309738002522494720081625150040703722277150409022412515319801710097609557750225823854088772233815490310594062621520861069312) * (40622330080269532579427345544436825815595335455692043054582556886382138055580522913192005688781728050044367980795557192660949441924461586504815483009782209576960 : Int) = (2555943947924819391629675548798673808718089786504463341669377148982067144403369125725849247855258106306235673979914801637928778794262121363862928369592997922357 : Int) * 89369126176592971674740160197761016794309738002522494720081625150040703722277150409022412515319801710097609557750225823854088772233815490310594062621520861069312 * 1170915340155 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogP6) / ((1 : Rat) - (q11EdgeS003G029082F03LogY ^ 2))))) + ((q11EdgeS003G029082F03LogUp - q11EdgeS003G029082F03LogDown) / q11EdgeS003G029082F03LogDown)) = N3.frac (2555943947924819391629675548798673808718089786504463341669377148982067144403369125725849247855258106306235673979914801637928778794262121363862928369592997922357) (40622330080269532579427345544436825815595335455692043054582556886382138055580522913192005688781728050044367980795557192660949441924461586504815483009782209576960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G029082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (40622330080269532579427345544436825815595335455692043054582556886382138055580522913192005688781728050044367980795557192660949441924461586504815483009782209576960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (774809457402601863468691740883575931846529683221665249911929261901514779197321375144806016708025513649833068481360572674960125769128066759201345119662899200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2555943947924819391629675548798673808718089786504463341669377148982067144403369125725849247855258106306235673979914801637928778794262121363862928369592997922357 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 40622330080269532579427345544436825815595335455692043054582556886382138055580522913192005688781728050044367980795557192660949441924461586504815483009782209576960) * (774809457402601863468691740883575931846529683221665249911929261901514779197321375144806016708025513649833068481360572674960125769128066759201345119662899200000000000000000000 : Int) = (2734035716295170518088414944247947876558762249892725713889250554113443422608168555209161965898094218647508678437570667513280841025888206482025009019945252356321319411770113953 : Int) * 40622330080269532579427345544436825815595335455692043054582556886382138055580522913192005688781728050044367980795557192660949441924461586504815483009782209576960 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogP6) / ((1 : Rat) - (q11EdgeS003G029082F03LogY ^ 2))))) + ((q11EdgeS003G029082F03LogUp - q11EdgeS003G029082F03LogDown) / q11EdgeS003G029082F03LogDown)) + ((q11EdgeS003G029082F03LogK : Rat) * L2.hi)) = N3.frac (2734035716295170518088414944247947876558762249892725713889250554113443422608168555209161965898094218647508678437570667513280841025888206482025009019945252356321319411770113953) (774809457402601863468691740883575931846529683221665249911929261901514779197321375144806016708025513649833068481360572674960125769128066759201345119662899200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (774809457402601863468691740883575931846529683221665249911929261901514779197321375144806016708025513649833068481360572674960125769128066759201345119662899200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3879797842037 : Int) * 774809457402601863468691740883575931846529683221665249911929261901514779197321375144806016708025513649833068481360572674960125769128066759201345119662899200000000000000000000 ≤ (2734035716294508805373312387051834037549478694547769005350554250166256316477915661209967413604284154535262923858765611003725742273175039341970945438534756016839697146621018207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223918611470758244643520278232375951766952728332902475204361607444849515022900635191963322550043444827733458752903503367353679224263226365233891375371806536138266953102917632 rfl
  have hInt114 : (2734035716294508805373312387051834037549478694547769005350554250166256316477915661209967413604284154535262923858765611003725742273175039341970945438534756016839697146621018207 : Int) * 1099511627776 < ((3879797842037 : Int)+1) * 774809457402601863468691740883575931846529683221665249911929261901514779197321375144806016708025513649833068481360572674960125769128066759201345119662899200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 550890845931843618825171462651199980079576954888762774707567654456665264174420739952842694157982068822099609728457069307606446544864840393967453744291092663861733046897082367 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogP6) / ((1 : Rat) - (q11EdgeS003G029082F03LogY ^ 2))))) + ((q11EdgeS003G029082F03LogK : Rat) * L2.lo))) = N3.frac (3879797842037) 1099511627776 := root129_rdn_cert (3879797842037 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (774809457402601863468691740883575931846529683221665249911929261901514779197321375144806016708025513649833068481360572674960125769128066759201345119662899200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3879797842039 : Int)-1) * 774809457402601863468691740883575931846529683221665249911929261901514779197321375144806016708025513649833068481360572674960125769128066759201345119662899200000000000000000000 < (2734035716295170518088414944247947876558762249892725713889250554113443422608168555209161965898094218647508678437570667513280841025888206482025009019945252356321319411770113953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176669978570645582654098127846569132802358842744408663178981343256562495414763885525815506868267923065253342072134457848475252044333176646087670531236900127384805972039958527 rfl
  have hInt118 : (2734035716295170518088414944247947876558762249892725713889250554113443422608168555209161965898094218647508678437570667513280841025888206482025009019945252356321319411770113953 : Int) * 1099511627776 ≤ (3879797842039 : Int) * 774809457402601863468691740883575931846529683221665249911929261901514779197321375144806016708025513649833068481360572674960125769128066759201345119662899200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 598139478831956280814593613037006799044170840477256586732947918644952283782557489618990509839757590584579726409226114826484873724794890113113674588425999072615194027960041472 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogP6) / ((1 : Rat) - (q11EdgeS003G029082F03LogY ^ 2))))) + ((q11EdgeS003G029082F03LogUp - q11EdgeS003G029082F03LogDown) / q11EdgeS003G029082F03LogDown)) + ((q11EdgeS003G029082F03LogK : Rat) * L2.hi))) = N3.frac (3879797842039) 1099511627776 := root129_rup_cert (3879797842039 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G029082F03LogPositive.lo = N3.frac (3879797842037) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G029082F03LogPositive.hi = N3.frac (3879797842039) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3879797842037 : Int) * 1099511627776 = (3879797842037 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogP6) / ((1 : Rat) - (q11EdgeS003G029082F03LogY ^ 2))))) + ((q11EdgeS003G029082F03LogK : Rat) * L2.lo))) = q11EdgeS003G029082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3879797842039 : Int) * 1099511627776 = (3879797842039 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082F03LogY * q11EdgeS003G029082F03LogP6) / ((1 : Rat) - (q11EdgeS003G029082F03LogY ^ 2))))) + ((q11EdgeS003G029082F03LogUp - q11EdgeS003G029082F03LogDown) / q11EdgeS003G029082F03LogDown)) + ((q11EdgeS003G029082F03LogK : Rat) * L2.hi))) = q11EdgeS003G029082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G029082F03LogValue : QI := ⟨((3879797842037 : Rat) / 1099511627776), ((3879797842039 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G029082F03LogValue_exact : logI q11EdgeS003G029082F03LogArgument = q11EdgeS003G029082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G029082F03LogArgument q11EdgeS003G029082F03LogK q11EdgeS003G029082F03LogPositive q11EdgeS003G029082F03LogValue q11EdgeS003G029082F03LogK_exact q11EdgeS003G029082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F03LogArgument = N3.frac (909978933055932130554874277024006338493684041) (26702731604872760189284668915924876025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26702731604872760189284668915924876025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26702731604872760189284668915924876024999999 rfl
  have hInt7 : (0 : Int) * 26702731604872760189284668915924876025000000 < (909978933055932130554874277024006338493684041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 909978933055932130554874277024006338493684040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G029082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082F03LogPositive.lo = N3.frac (3879797842037) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G029082F03LogPositive.hi = N3.frac (3879797842039) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G029082F03LogValue.lo = N3.frac (3879797842037) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G029082F03LogValue.hi = N3.frac (3879797842039) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3879797842037 : Int) * 1099511627776 = (3879797842037 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G029082F03LogPositive.lo = q11EdgeS003G029082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3879797842039 : Int) * 1099511627776 = (3879797842039 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G029082F03LogPositive.hi = q11EdgeS003G029082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G029082F03AtanMagnitude : Rat := ((30092986275079575750429 : Rat) / 2095497579050000000000)
def q11EdgeS003G029082F03AtanReduced : Rat := ((2095497579050000000000 : Rat) / 30092986275079575750429)
def q11EdgeS003G029082F03AtanRatio : Rat := ((2095497579050000000000 : Rat) / 30092986275079575750429)
def q11EdgeS003G029082F03AtanDown : Rat := ((38281743345 : Rat) / 549755813888)
def q11EdgeS003G029082F03AtanUp : Rat := ((76563486691 : Rat) / 1099511627776)
def q11EdgeS003G029082F03AtanIndex : Nat := 0
theorem q11EdgeS003G029082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G029082F03AtanArgument = q11EdgeS003G029082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G029082F03AtanArgument = N3.frac (30092986275079575750429) (2095497579050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (0 : Int) * 2095497579050000000000 ≤ (30092986275079575750429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30092986275079575750429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G029082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G029082F03AtanMagnitude = N3.frac (30092986275079575750429) (2095497579050000000000) := rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30092986275079575750429 : Int) * 2095497579050000000000 = (30092986275079575750429 : Int) * 2095497579050000000000 := rfl
  have hBridge11 : q11EdgeS003G029082F03AtanArgument = q11EdgeS003G029082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G029082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G029082F03AtanMagnitude = q11EdgeS003G029082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G029082F03AtanMagnitude = N3.frac (30092986275079575750429) (2095497579050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (1 : Int) * 2095497579050000000000 < (30092986275079575750429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27997488696029575750428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G029082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30092986275079575750429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30092986275079575750429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2095497579050000000000 * (30092986275079575750429 : Int) = (2095497579050000000000 : Int) * 1 * (30092986275079575750429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G029082F03AtanMagnitude) = N3.frac (2095497579050000000000) (30092986275079575750429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G029082F03AtanReduced = N3.frac (2095497579050000000000) (30092986275079575750429) := rfl
  have hInt14 : (30092986275079575750429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (30092986275079575750429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2095497579050000000000 : Int) * 30092986275079575750429 = (2095497579050000000000 : Int) * 30092986275079575750429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G029082F03AtanMagnitude) = q11EdgeS003G029082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G029082F03AtanIndex_exact : atIdx q11EdgeS003G029082F03AtanReduced = q11EdgeS003G029082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G029082F03AtanReduced = N3.frac (2095497579050000000000) (30092986275079575750429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (30092986275079575750429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30092986275079575750428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2095497579050000000000 : Int) * 8 < (1 : Int) * 30092986275079575750429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13329005642679575750428 rfl
  have hBridge13 : q11EdgeS003G029082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G029082F03AtanIndex]
theorem q11EdgeS003G029082F03AtanRatio_exact : (q11EdgeS003G029082F03AtanReduced - (q11EdgeS003G029082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G029082F03AtanReduced * ((q11EdgeS003G029082F03AtanIndex : Rat) / 4)) = q11EdgeS003G029082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G029082F03AtanReduced = N3.frac (2095497579050000000000) (30092986275079575750429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G029082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G029082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G029082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G029082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30092986275079575750429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30092986275079575750429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2095497579050000000000 : Int) * 1 - (0 : Int) * 30092986275079575750429) * (30092986275079575750429 : Int) = (2095497579050000000000 : Int) * 30092986275079575750429 * 1 := rfl
  have hBridge16 : (q11EdgeS003G029082F03AtanReduced - ((q11EdgeS003G029082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2095497579050000000000) (30092986275079575750429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30092986275079575750429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2095497579050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 30092986275079575750429 * 1 := rfl
  have hBridge22 : (q11EdgeS003G029082F03AtanReduced * ((q11EdgeS003G029082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G029082F03AtanReduced * ((q11EdgeS003G029082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30092986275079575750429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30092986275079575750429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2095497579050000000000 : Int) * 1 * (30092986275079575750429 : Int) = (2095497579050000000000 : Int) * 30092986275079575750429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082F03AtanReduced - ((q11EdgeS003G029082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082F03AtanReduced * ((q11EdgeS003G029082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2095497579050000000000) (30092986275079575750429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G029082F03AtanRatio = N3.frac (2095497579050000000000) (30092986275079575750429) := rfl
  have hInt35 : (30092986275079575750429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (30092986275079575750429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2095497579050000000000 : Int) * 30092986275079575750429 = (2095497579050000000000 : Int) * 30092986275079575750429 := rfl
  have hBridge38 : ((q11EdgeS003G029082F03AtanReduced - ((q11EdgeS003G029082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082F03AtanReduced * ((q11EdgeS003G029082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G029082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G029082F03AtanDown_exact : rdn q11EdgeS003G029082F03AtanRatio = q11EdgeS003G029082F03AtanDown := by
  have hBridge1 : q11EdgeS003G029082F03AtanRatio = N3.frac (2095497579050000000000) (30092986275079575750429) := rfl
  have hInt2 : 0 < (30092986275079575750429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (76563486690 : Int) * 30092986275079575750429 ≤ (2095497579050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7524959033982496709990 rfl
  have hInt4 : (2095497579050000000000 : Int) * 1099511627776 < ((76563486690 : Int)+1) * 30092986275079575750429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22568027241097079040438 rfl
  have hBridge5 : (rdn q11EdgeS003G029082F03AtanRatio) = N3.frac (76563486690) 1099511627776 := root129_rdn_cert (76563486690 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082F03AtanDown = N3.frac (38281743345) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76563486690 : Int) * 549755813888 = (38281743345 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G029082F03AtanRatio) = q11EdgeS003G029082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G029082F03AtanUp_exact : rup q11EdgeS003G029082F03AtanRatio = q11EdgeS003G029082F03AtanUp := by
  have hBridge1 : q11EdgeS003G029082F03AtanRatio = N3.frac (2095497579050000000000) (30092986275079575750429) := rfl
  have hInt2 : 0 < (30092986275079575750429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((76563486691 : Int)-1) * 30092986275079575750429 < (2095497579050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7524959033982496709989 rfl
  have hInt4 : (2095497579050000000000 : Int) * 1099511627776 ≤ (76563486691 : Int) * 30092986275079575750429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22568027241097079040439 rfl
  have hBridge5 : (rup q11EdgeS003G029082F03AtanRatio) = N3.frac (76563486691) 1099511627776 := root129_rup_cert (76563486691 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082F03AtanUp = N3.frac (76563486691) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76563486691 : Int) * 1099511627776 = (76563486691 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G029082F03AtanRatio) = q11EdgeS003G029082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G029082F03AtanH0 : Rat := ((193860154121228514571579579723544318269677850935998677698245474213648334393366299578640442248572466119301311336812413273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS003G029082F03AtanH1 : Rat := ((640602149193458679250739615187044937372048073894923854850670632850625495780909364625567449915797 : Rat) / (231 * 2 ^ 312))
def q11EdgeS003G029082F03AtanH2 : Rat := ((2118403029350210050517634881226290506132153602021883928113039968295479293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G029082F03AtanH3 : Rat := ((1001008001989602777528524794939271935166238668871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G029082F03AtanH4 : Rat := ((3311356577078438164340759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G029082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082F03AtanP1 : Rat := ((1465491873532451789025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G029082F03AtanP2 : Rat := ((2147666431389655668444401095285923110450625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G029082F03AtanP3 : Rat := ((3147387702259981311996011935035772531597931559328652955179390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G029082F03AtanP4 : Rat := ((4612471100517978558685643984441271857808453565628630242606879411958510303090562890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G029082F03AtanP5 : Rat := ((6759538914712382157438973108718784445501884756863126273450004533552468585035735489160790588332556650390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G029082F03AtanP6 : Rat := ((9906049348337364772319736357340794491318006120996313679914906047087234803242052310750205902216596837100615293043274746337890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G029082F03AtanH6_exact : hsum (-q11EdgeS003G029082F03AtanDown ^ 2) 6 0 = q11EdgeS003G029082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G029082F03AtanDown = N3.frac (38281743345) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38281743345 : Int) * (38281743345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1465491873532451789025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F03AtanDown ^ 2) = (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) := pow_two q11EdgeS003G029082F03AtanDown
  have hBridge8 : (q11EdgeS003G029082F03AtanDown ^ 2) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F03AtanDown ^ 2)) = N3.frac (-1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G029082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G029082F03AtanH5_exact : hsum (-q11EdgeS003G029082F03AtanDown ^ 2) 5 1 = q11EdgeS003G029082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G029082F03AtanDown = N3.frac (38281743345) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38281743345 : Int) * (38281743345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1465491873532451789025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F03AtanDown ^ 2) = (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) := pow_two q11EdgeS003G029082F03AtanDown
  have hBridge8 : (q11EdgeS003G029082F03AtanDown ^ 2) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F03AtanDown ^ 2)) = N3.frac (-1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1465491873532451789025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F03AtanDown ^ 2)) * q11EdgeS003G029082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082F03AtanDown ^ 2)) * q11EdgeS003G029082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082F03AtanDown ^ 2)) * q11EdgeS003G029082F03AtanH6)) = q11EdgeS003G029082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F03AtanDown ^ 2) 5 0 q11EdgeS003G029082F03AtanH6 q11EdgeS003G029082F03AtanH5 q11EdgeS003G029082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_584947d9997de2ab : q11EdgeS003G029082F03AtanH4 = N3.frac (3311356577078438164340759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G029082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F03AtanH4_exact : hsum (-q11EdgeS003G029082F03AtanDown ^ 2) 4 2 = q11EdgeS003G029082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G029082F03AtanDown = N3.frac (38281743345) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38281743345 : Int) * (38281743345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1465491873532451789025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F03AtanDown ^ 2) = (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) := pow_two q11EdgeS003G029082F03AtanDown
  have hBridge8 : (q11EdgeS003G029082F03AtanDown ^ 2) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F03AtanDown ^ 2)) = N3.frac (-1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F03AtanH4 = N3.frac (3311356577078438164340759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_584947d9997de2ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1465491873532451789025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1465491873532451789025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F03AtanDown ^ 2)) * q11EdgeS003G029082F03AtanH5) = N3.frac (-1465491873532451789025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1465491873532451789025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3311356577078438164340759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082F03AtanDown ^ 2)) * q11EdgeS003G029082F03AtanH5)) = N3.frac (3311356577078438164340759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3311356577078438164340759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3311356577078438164340759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082F03AtanDown ^ 2)) * q11EdgeS003G029082F03AtanH5)) = q11EdgeS003G029082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F03AtanDown ^ 2) 4 1 q11EdgeS003G029082F03AtanH5 q11EdgeS003G029082F03AtanH4 q11EdgeS003G029082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_04e7480b0f895afa : q11EdgeS003G029082F03AtanH3 = N3.frac (1001008001989602777528524794939271935166238668871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G029082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F03AtanH3_exact : hsum (-q11EdgeS003G029082F03AtanDown ^ 2) 3 3 = q11EdgeS003G029082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G029082F03AtanDown = N3.frac (38281743345) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38281743345 : Int) * (38281743345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1465491873532451789025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F03AtanDown ^ 2) = (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) := pow_two q11EdgeS003G029082F03AtanDown
  have hBridge8 : (q11EdgeS003G029082F03AtanDown ^ 2) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F03AtanDown ^ 2)) = N3.frac (-1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F03AtanH3 = N3.frac (1001008001989602777528524794939271935166238668871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_04e7480b0f895afa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F03AtanH4 = N3.frac (3311356577078438164340759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_584947d9997de2ab
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1465491873532451789025 : Int) * (3311356577078438164340759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-539196239341854105215503936167520121030707775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F03AtanDown ^ 2)) * q11EdgeS003G029082F03AtanH4) = N3.frac (-539196239341854105215503936167520121030707775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-539196239341854105215503936167520121030707775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1001008001989602777528524794939271935166238668871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082F03AtanDown ^ 2)) * q11EdgeS003G029082F03AtanH4)) = N3.frac (1001008001989602777528524794939271935166238668871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1001008001989602777528524794939271935166238668871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1001008001989602777528524794939271935166238668871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082F03AtanDown ^ 2)) * q11EdgeS003G029082F03AtanH4)) = q11EdgeS003G029082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F03AtanDown ^ 2) 3 2 q11EdgeS003G029082F03AtanH4 q11EdgeS003G029082F03AtanH3 q11EdgeS003G029082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_90fa447a65fc2d8d : q11EdgeS003G029082F03AtanH2 = N3.frac (2118403029350210050517634881226290506132153602021883928113039968295479293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G029082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F03AtanH2_exact : hsum (-q11EdgeS003G029082F03AtanDown ^ 2) 2 4 = q11EdgeS003G029082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G029082F03AtanDown = N3.frac (38281743345) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38281743345 : Int) * (38281743345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1465491873532451789025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F03AtanDown ^ 2) = (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) := pow_two q11EdgeS003G029082F03AtanDown
  have hBridge8 : (q11EdgeS003G029082F03AtanDown ^ 2) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F03AtanDown ^ 2)) = N3.frac (-1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F03AtanH2 = N3.frac (2118403029350210050517634881226290506132153602021883928113039968295479293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_90fa447a65fc2d8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F03AtanH3 = N3.frac (1001008001989602777528524794939271935166238668871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_04e7480b0f895afa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1465491873532451789025 : Int) * (1001008001989602777528524794939271935166238668871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1466969092256719202453984871006666644557592281319026175403498526940775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F03AtanDown ^ 2)) * q11EdgeS003G029082F03AtanH3) = N3.frac (-1466969092256719202453984871006666644557592281319026175403498526940775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1466969092256719202453984871006666644557592281319026175403498526940775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2118403029350210050517634881226290506132153602021883928113039968295479293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082F03AtanDown ^ 2)) * q11EdgeS003G029082F03AtanH3)) = N3.frac (2118403029350210050517634881226290506132153602021883928113039968295479293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2118403029350210050517634881226290506132153602021883928113039968295479293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2118403029350210050517634881226290506132153602021883928113039968295479293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082F03AtanDown ^ 2)) * q11EdgeS003G029082F03AtanH3)) = q11EdgeS003G029082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F03AtanDown ^ 2) 2 3 q11EdgeS003G029082F03AtanH3 q11EdgeS003G029082F03AtanH2 q11EdgeS003G029082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3e1ee78f4cdde605 : q11EdgeS003G029082F03AtanH1 = N3.frac (640602149193458679250739615187044937372048073894923854850670632850625495780909364625567449915797) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G029082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F03AtanH1_exact : hsum (-q11EdgeS003G029082F03AtanDown ^ 2) 1 5 = q11EdgeS003G029082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G029082F03AtanDown = N3.frac (38281743345) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38281743345 : Int) * (38281743345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1465491873532451789025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F03AtanDown ^ 2) = (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) := pow_two q11EdgeS003G029082F03AtanDown
  have hBridge8 : (q11EdgeS003G029082F03AtanDown ^ 2) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F03AtanDown ^ 2)) = N3.frac (-1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F03AtanH1 = N3.frac (640602149193458679250739615187044937372048073894923854850670632850625495780909364625567449915797) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3e1ee78f4cdde605
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F03AtanH2 = N3.frac (2118403029350210050517634881226290506132153602021883928113039968295479293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_90fa447a65fc2d8d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1465491873532451789025 : Int) * (2118403029350210050517634881226290506132153602021883928113039968295479293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-620900484875852156546002457255219866098881906721037036654325250717177038016308603675538431865 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F03AtanDown ^ 2)) * q11EdgeS003G029082F03AtanH2) = N3.frac (-620900484875852156546002457255219866098881906721037036654325250717177038016308603675538431865) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-620900484875852156546002457255219866098881906721037036654325250717177038016308603675538431865 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (640602149193458679250739615187044937372048073894923854850670632850625495780909364625567449915797 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082F03AtanDown ^ 2)) * q11EdgeS003G029082F03AtanH2)) = N3.frac (640602149193458679250739615187044937372048073894923854850670632850625495780909364625567449915797) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (640602149193458679250739615187044937372048073894923854850670632850625495780909364625567449915797 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (640602149193458679250739615187044937372048073894923854850670632850625495780909364625567449915797 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082F03AtanDown ^ 2)) * q11EdgeS003G029082F03AtanH2)) = q11EdgeS003G029082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F03AtanDown ^ 2) 1 4 q11EdgeS003G029082F03AtanH2 q11EdgeS003G029082F03AtanH1 q11EdgeS003G029082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_178f07cc8ba317c0 : q11EdgeS003G029082F03AtanH0 = N3.frac (193860154121228514571579579723544318269677850935998677698245474213648334393366299578640442248572466119301311336812413273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G029082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F03AtanH0_exact : hsum (-q11EdgeS003G029082F03AtanDown ^ 2) 0 6 = q11EdgeS003G029082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G029082F03AtanDown = N3.frac (38281743345) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38281743345 : Int) * (38281743345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1465491873532451789025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F03AtanDown ^ 2) = (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) := pow_two q11EdgeS003G029082F03AtanDown
  have hBridge8 : (q11EdgeS003G029082F03AtanDown ^ 2) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F03AtanDown ^ 2)) = N3.frac (-1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F03AtanH0 = N3.frac (193860154121228514571579579723544318269677850935998677698245474213648334393366299578640442248572466119301311336812413273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_178f07cc8ba317c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F03AtanH1 = N3.frac (640602149193458679250739615187044937372048073894923854850670632850625495780909364625567449915797) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3e1ee78f4cdde605
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1465491873532451789025 : Int) * (640602149193458679250739615187044937372048073894923854850670632850625495780909364625567449915797 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-312932414603478986531529889963410561755104188855043481403715682474582496571954314409061855500398158593751399419575975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F03AtanDown ^ 2)) * q11EdgeS003G029082F03AtanH1) = N3.frac (-312932414603478986531529889963410561755104188855043481403715682474582496571954314409061855500398158593751399419575975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-312932414603478986531529889963410561755104188855043481403715682474582496571954314409061855500398158593751399419575975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193860154121228514571579579723544318269677850935998677698245474213648334393366299578640442248572466119301311336812413273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082F03AtanDown ^ 2)) * q11EdgeS003G029082F03AtanH1)) = N3.frac (193860154121228514571579579723544318269677850935998677698245474213648334393366299578640442248572466119301311336812413273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193860154121228514571579579723544318269677850935998677698245474213648334393366299578640442248572466119301311336812413273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193860154121228514571579579723544318269677850935998677698245474213648334393366299578640442248572466119301311336812413273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082F03AtanDown ^ 2)) * q11EdgeS003G029082F03AtanH1)) = q11EdgeS003G029082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F03AtanDown ^ 2) 0 5 q11EdgeS003G029082F03AtanH1 q11EdgeS003G029082F03AtanH0 q11EdgeS003G029082F03AtanH1_exact hBridge33
theorem q11EdgeS003G029082F03AtanP0_exact : (q11EdgeS003G029082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G029082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G029082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3e772cc739128f4a : q11EdgeS003G029082F03AtanP1 = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G029082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F03AtanP1_exact : (q11EdgeS003G029082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G029082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G029082F03AtanP1 = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3e772cc739128f4a
  have hBridge2 : q11EdgeS003G029082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082F03AtanDown = N3.frac (38281743345) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38281743345 : Int) * (38281743345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1465491873532451789025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F03AtanDown ^ 2) = (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) := pow_two q11EdgeS003G029082F03AtanDown
  have hBridge10 : (q11EdgeS003G029082F03AtanDown ^ 2) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1465491873532451789025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1465491873532451789025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F03AtanP0 * (q11EdgeS003G029082F03AtanDown ^ 2)) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1465491873532451789025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1465491873532451789025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F03AtanP0 * (q11EdgeS003G029082F03AtanDown ^ 2)) = q11EdgeS003G029082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F03AtanDown ^ 2) 0 q11EdgeS003G029082F03AtanP0 q11EdgeS003G029082F03AtanP1 q11EdgeS003G029082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7095236ee00c746f : q11EdgeS003G029082F03AtanP2 = N3.frac (2147666431389655668444401095285923110450625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G029082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F03AtanP2_exact : (q11EdgeS003G029082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G029082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G029082F03AtanP2 = N3.frac (2147666431389655668444401095285923110450625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7095236ee00c746f
  have hBridge2 : q11EdgeS003G029082F03AtanP1 = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3e772cc739128f4a
  have hBridge3 : q11EdgeS003G029082F03AtanDown = N3.frac (38281743345) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38281743345 : Int) * (38281743345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1465491873532451789025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F03AtanDown ^ 2) = (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) := pow_two q11EdgeS003G029082F03AtanDown
  have hBridge10 : (q11EdgeS003G029082F03AtanDown ^ 2) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1465491873532451789025 : Int) * (1465491873532451789025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2147666431389655668444401095285923110450625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F03AtanP1 * (q11EdgeS003G029082F03AtanDown ^ 2)) = N3.frac (2147666431389655668444401095285923110450625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2147666431389655668444401095285923110450625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2147666431389655668444401095285923110450625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F03AtanP1 * (q11EdgeS003G029082F03AtanDown ^ 2)) = q11EdgeS003G029082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F03AtanDown ^ 2) 1 q11EdgeS003G029082F03AtanP1 q11EdgeS003G029082F03AtanP2 q11EdgeS003G029082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6612377a4372f574 : q11EdgeS003G029082F03AtanP3 = N3.frac (3147387702259981311996011935035772531597931559328652955179390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G029082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F03AtanP3_exact : (q11EdgeS003G029082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G029082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G029082F03AtanP3 = N3.frac (3147387702259981311996011935035772531597931559328652955179390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6612377a4372f574
  have hBridge2 : q11EdgeS003G029082F03AtanP2 = N3.frac (2147666431389655668444401095285923110450625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7095236ee00c746f
  have hBridge3 : q11EdgeS003G029082F03AtanDown = N3.frac (38281743345) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38281743345 : Int) * (38281743345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1465491873532451789025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F03AtanDown ^ 2) = (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) := pow_two q11EdgeS003G029082F03AtanDown
  have hBridge10 : (q11EdgeS003G029082F03AtanDown ^ 2) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2147666431389655668444401095285923110450625 : Int) * (1465491873532451789025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3147387702259981311996011935035772531597931559328652955179390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F03AtanP2 * (q11EdgeS003G029082F03AtanDown ^ 2)) = N3.frac (3147387702259981311996011935035772531597931559328652955179390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3147387702259981311996011935035772531597931559328652955179390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3147387702259981311996011935035772531597931559328652955179390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F03AtanP2 * (q11EdgeS003G029082F03AtanDown ^ 2)) = q11EdgeS003G029082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F03AtanDown ^ 2) 2 q11EdgeS003G029082F03AtanP2 q11EdgeS003G029082F03AtanP3 q11EdgeS003G029082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9bd0c530b15f15cf : q11EdgeS003G029082F03AtanP4 = N3.frac (4612471100517978558685643984441271857808453565628630242606879411958510303090562890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G029082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F03AtanP4_exact : (q11EdgeS003G029082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G029082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G029082F03AtanP4 = N3.frac (4612471100517978558685643984441271857808453565628630242606879411958510303090562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9bd0c530b15f15cf
  have hBridge2 : q11EdgeS003G029082F03AtanP3 = N3.frac (3147387702259981311996011935035772531597931559328652955179390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6612377a4372f574
  have hBridge3 : q11EdgeS003G029082F03AtanDown = N3.frac (38281743345) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38281743345 : Int) * (38281743345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1465491873532451789025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F03AtanDown ^ 2) = (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) := pow_two q11EdgeS003G029082F03AtanDown
  have hBridge10 : (q11EdgeS003G029082F03AtanDown ^ 2) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3147387702259981311996011935035772531597931559328652955179390625 : Int) * (1465491873532451789025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4612471100517978558685643984441271857808453565628630242606879411958510303090562890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F03AtanP3 * (q11EdgeS003G029082F03AtanDown ^ 2)) = N3.frac (4612471100517978558685643984441271857808453565628630242606879411958510303090562890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4612471100517978558685643984441271857808453565628630242606879411958510303090562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4612471100517978558685643984441271857808453565628630242606879411958510303090562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F03AtanP3 * (q11EdgeS003G029082F03AtanDown ^ 2)) = q11EdgeS003G029082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F03AtanDown ^ 2) 3 q11EdgeS003G029082F03AtanP3 q11EdgeS003G029082F03AtanP4 q11EdgeS003G029082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_882c97dadf123da2 : q11EdgeS003G029082F03AtanP5 = N3.frac (6759538914712382157438973108718784445501884756863126273450004533552468585035735489160790588332556650390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G029082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F03AtanP5_exact : (q11EdgeS003G029082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G029082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G029082F03AtanP5 = N3.frac (6759538914712382157438973108718784445501884756863126273450004533552468585035735489160790588332556650390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_882c97dadf123da2
  have hBridge2 : q11EdgeS003G029082F03AtanP4 = N3.frac (4612471100517978558685643984441271857808453565628630242606879411958510303090562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9bd0c530b15f15cf
  have hBridge3 : q11EdgeS003G029082F03AtanDown = N3.frac (38281743345) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38281743345 : Int) * (38281743345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1465491873532451789025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F03AtanDown ^ 2) = (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) := pow_two q11EdgeS003G029082F03AtanDown
  have hBridge10 : (q11EdgeS003G029082F03AtanDown ^ 2) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4612471100517978558685643984441271857808453565628630242606879411958510303090562890625 : Int) * (1465491873532451789025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6759538914712382157438973108718784445501884756863126273450004533552468585035735489160790588332556650390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F03AtanP4 * (q11EdgeS003G029082F03AtanDown ^ 2)) = N3.frac (6759538914712382157438973108718784445501884756863126273450004533552468585035735489160790588332556650390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6759538914712382157438973108718784445501884756863126273450004533552468585035735489160790588332556650390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6759538914712382157438973108718784445501884756863126273450004533552468585035735489160790588332556650390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F03AtanP4 * (q11EdgeS003G029082F03AtanDown ^ 2)) = q11EdgeS003G029082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F03AtanDown ^ 2) 4 q11EdgeS003G029082F03AtanP4 q11EdgeS003G029082F03AtanP5 q11EdgeS003G029082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ec16342b7b1a025b : q11EdgeS003G029082F03AtanP6 = N3.frac (9906049348337364772319736357340794491318006120996313679914906047087234803242052310750205902216596837100615293043274746337890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G029082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F03AtanP6_exact : (q11EdgeS003G029082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G029082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G029082F03AtanP6 = N3.frac (9906049348337364772319736357340794491318006120996313679914906047087234803242052310750205902216596837100615293043274746337890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ec16342b7b1a025b
  have hBridge2 : q11EdgeS003G029082F03AtanP5 = N3.frac (6759538914712382157438973108718784445501884756863126273450004533552468585035735489160790588332556650390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_882c97dadf123da2
  have hBridge3 : q11EdgeS003G029082F03AtanDown = N3.frac (38281743345) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38281743345 : Int) * (38281743345 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1465491873532451789025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F03AtanDown ^ 2) = (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanDown) := pow_two q11EdgeS003G029082F03AtanDown
  have hBridge10 : (q11EdgeS003G029082F03AtanDown ^ 2) = N3.frac (1465491873532451789025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6759538914712382157438973108718784445501884756863126273450004533552468585035735489160790588332556650390625 : Int) * (1465491873532451789025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9906049348337364772319736357340794491318006120996313679914906047087234803242052310750205902216596837100615293043274746337890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F03AtanP5 * (q11EdgeS003G029082F03AtanDown ^ 2)) = N3.frac (9906049348337364772319736357340794491318006120996313679914906047087234803242052310750205902216596837100615293043274746337890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9906049348337364772319736357340794491318006120996313679914906047087234803242052310750205902216596837100615293043274746337890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9906049348337364772319736357340794491318006120996313679914906047087234803242052310750205902216596837100615293043274746337890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F03AtanP5 * (q11EdgeS003G029082F03AtanDown ^ 2)) = q11EdgeS003G029082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F03AtanDown ^ 2) 5 q11EdgeS003G029082F03AtanP5 q11EdgeS003G029082F03AtanP6 q11EdgeS003G029082F03AtanP5_exact hBridge19
def q11EdgeS003G029082F03AtanSeries : QI := ⟨((29158372179993000866044516640074190237821950610504121637263326393567161929502592038473455598806595236071724272381965875766316456328562785427510762999856195 : Rat) / (1001 * 2 ^ 507)), ((29158372180374513159958257537799052330922683224899848674861200609831194509681028163400103939830214697071218764543662110332553283456480106209956006358205373 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS003G029082F03AtanShifted : QI := ⟨((29158372179993000866044516640074190237821950610504121637263326393567161929502592038473455598806595236071724272381965875766316456328562785427510762999856195 : Rat) / (1001 * 2 ^ 507)), ((29158372180374513159958257537799052330922683224899848674861200609831194509681028163400103939830214697071218764543662110332553283456480106209956006358205373 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS003G029082F03AtanPositive : QI := ⟨((60048486210107979198386464128423802418132682920482154006380732537796330355370355919702341155504642377503165123987806459808621932205444923701063384684473433428151230827219 : Rat) / (95462799072265625 * 2 ^ 507)), ((60048486210144363046196332545855390249697203037457114348642423037735396441845061797672441128835360433975935113393377774983047140530582768232484110181900915671277564818733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS003G029082F03AtanValue : QI := ⟨((412667182603 : Rat) / 274877906944), ((825334365207 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_16f442ebfd751d9d : q11EdgeS003G029082F03AtanSeries.lo = N3.frac (29158372179993000866044516640074190237821950610504121637263326393567161929502592038473455598806595236071724272381965875766316456328562785427510762999856195) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_185885a4075840f9 : q11EdgeS003G029082F03AtanSeries.hi = N3.frac (29158372180374513159958257537799052330922683224899848674861200609831194509681028163400103939830214697071218764543662110332553283456480106209956006358205373) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F03AtanSeries_exact : atser q11EdgeS003G029082F03AtanRatio = q11EdgeS003G029082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G029082F03AtanRatio q11EdgeS003G029082F03AtanDown q11EdgeS003G029082F03AtanUp q11EdgeS003G029082F03AtanH0 q11EdgeS003G029082F03AtanP6 q11EdgeS003G029082F03AtanSeries
    q11EdgeS003G029082F03AtanDown_exact q11EdgeS003G029082F03AtanUp_exact q11EdgeS003G029082F03AtanH0_exact q11EdgeS003G029082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F03AtanDown = N3.frac (38281743345) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G029082F03AtanUp = N3.frac (76563486691) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G029082F03AtanH0 = N3.frac (193860154121228514571579579723544318269677850935998677698245474213648334393366299578640442248572466119301311336812413273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_178f07cc8ba317c0
  have hBridge7 : q11EdgeS003G029082F03AtanP6 = N3.frac (9906049348337364772319736357340794491318006120996313679914906047087234803242052310750205902216596837100615293043274746337890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ec16342b7b1a025b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (38281743345 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38281743345 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G029082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (38281743345 : Int) * (193860154121228514571579579723544318269677850935998677698245474213648334393366299578640442248572466119301311336812413273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (7421304664891014010924802102219689645732801985363069400903608600654701233333584951041895054197145840612800951317791655327057418185 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanH0) = N3.frac (7421304664891014010924802102219689645732801985363069400903608600654701233333584951041895054197145840612800951317791655327057418185) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38281743345 : Int) * (9906049348337364772319736357340794491318006120996313679914906047087234803242052310750205902216596837100615293043274746337890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (379220838715955500687588507509785501415025741101119895985614914734382007563463820471203566754559926717224528589864607817627107554931640625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanP6) = N3.frac (379220838715955500687588507509785501415025741101119895985614914734382007563463820471203566754559926717224528589864607817627107554931640625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (379220838715955500687588507509785501415025741101119895985614914734382007563463820471203566754559926717224528589864607817627107554931640625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (379220838715955500687588507509785501415025741101119895985614914734382007563463820471203566754559926717224528589864607817627107554931640625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanP6) / (13 : Rat)) = N3.frac (379220838715955500687588507509785501415025741101119895985614914734382007563463820471203566754559926717224528589864607817627107554931640625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((7421304664891014010924802102219689645732801985363069400903608600654701233333584951041895054197145840612800951317791655327057418185 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (379220838715955500687588507509785501415025741101119895985614914734382007563463820471203566754559926717224528589864607817627107554931640625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (29158372179993000866044516640074190237821950610504121637263326393567161929502592038473455598806595236071724272381965875766316456328562785427510762999856195 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanH0) - ((q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanP6) / (13 : Rat))) = N3.frac (29158372179993000866044516640074190237821950610504121637263326393567161929502592038473455598806595236071724272381965875766316456328562785427510762999856195) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((7421304664891014010924802102219689645732801985363069400903608600654701233333584951041895054197145840612800951317791655327057418185 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (379220838715955500687588507509785501415025741101119895985614914734382007563463820471203566754559926717224528589864607817627107554931640625 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (29158372179993059266053678897221296126452107117471339551227455966031143714199461133302620372234947801421004474610680328343719295478166700002074222472512445 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanH0) + ((q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanP6) / (13 : Rat))) = N3.frac (29158372179993059266053678897221296126452107117471339551227455966031143714199461133302620372234947801421004474610680328343719295478166700002074222472512445) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((76563486691 : Int) * 549755813888 - (38281743345 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G029082F03AtanUp - q11EdgeS003G029082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((29158372179993059266053678897221296126452107117471339551227455966031143714199461133302620372234947801421004474610680328343719295478166700002074222472512445 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (29158372180374513159958257537799052330922683224899848674861200609831194509681028163400103939830214697071218764543662110332553283456480106209956006358205373 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanH0) + ((q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G029082F03AtanUp - q11EdgeS003G029082F03AtanDown)) = N3.frac (29158372180374513159958257537799052330922683224899848674861200609831194509681028163400103939830214697071218764543662110332553283456480106209956006358205373) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G029082F03AtanSeries.lo = N3.frac (29158372179993000866044516640074190237821950610504121637263326393567161929502592038473455598806595236071724272381965875766316456328562785427510762999856195) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_16f442ebfd751d9d
  have hBridge52 : q11EdgeS003G029082F03AtanSeries.hi = N3.frac (29158372180374513159958257537799052330922683224899848674861200609831194509681028163400103939830214697071218764543662110332553283456480106209956006358205373) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_185885a4075840f9
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (29158372179993000866044516640074190237821950610504121637263326393567161929502592038473455598806595236071724272381965875766316456328562785427510762999856195 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (29158372179993000866044516640074190237821950610504121637263326393567161929502592038473455598806595236071724272381965875766316456328562785427510762999856195 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanH0) - ((q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanP6) / (13 : Rat))) = q11EdgeS003G029082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (29158372180374513159958257537799052330922683224899848674861200609831194509681028163400103939830214697071218764543662110332553283456480106209956006358205373 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (29158372180374513159958257537799052330922683224899848674861200609831194509681028163400103939830214697071218764543662110332553283456480106209956006358205373 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanH0) + ((q11EdgeS003G029082F03AtanDown * q11EdgeS003G029082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G029082F03AtanUp - q11EdgeS003G029082F03AtanDown)) = q11EdgeS003G029082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_03ae80b0d449c849 : q11EdgeS003G029082F03AtanShifted.lo = N3.frac (29158372179993000866044516640074190237821950610504121637263326393567161929502592038473455598806595236071724272381965875766316456328562785427510762999856195) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_99b7cf2340395818 : q11EdgeS003G029082F03AtanShifted.hi = N3.frac (29158372180374513159958257537799052330922683224899848674861200609831194509681028163400103939830214697071218764543662110332553283456480106209956006358205373) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F03AtanShifted_exact : atanS q11EdgeS003G029082F03AtanReduced = q11EdgeS003G029082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G029082F03AtanReduced q11EdgeS003G029082F03AtanRatio q11EdgeS003G029082F03AtanIndex q11EdgeS003G029082F03AtanSeries q11EdgeS003G029082F03AtanShifted
    q11EdgeS003G029082F03AtanIndex_exact q11EdgeS003G029082F03AtanRatio_exact q11EdgeS003G029082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F03AtanSeries.lo = N3.frac (29158372179993000866044516640074190237821950610504121637263326393567161929502592038473455598806595236071724272381965875766316456328562785427510762999856195) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_16f442ebfd751d9d
  have hBridge5 : q11EdgeS003G029082F03AtanSeries.hi = N3.frac (29158372180374513159958257537799052330922683224899848674861200609831194509681028163400103939830214697071218764543662110332553283456480106209956006358205373) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_185885a4075840f9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (29158372179993000866044516640074190237821950610504121637263326393567161929502592038473455598806595236071724272381965875766316456328562785427510762999856195 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (29158372179993000866044516640074190237821950610504121637263326393567161929502592038473455598806595236071724272381965875766316456328562785427510762999856195 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G029082F03AtanSeries.lo) = N3.frac (29158372179993000866044516640074190237821950610504121637263326393567161929502592038473455598806595236071724272381965875766316456328562785427510762999856195) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (29158372180374513159958257537799052330922683224899848674861200609831194509681028163400103939830214697071218764543662110332553283456480106209956006358205373 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (29158372180374513159958257537799052330922683224899848674861200609831194509681028163400103939830214697071218764543662110332553283456480106209956006358205373 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G029082F03AtanSeries.hi) = N3.frac (29158372180374513159958257537799052330922683224899848674861200609831194509681028163400103939830214697071218764543662110332553283456480106209956006358205373) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G029082F03AtanShifted.lo = N3.frac (29158372179993000866044516640074190237821950610504121637263326393567161929502592038473455598806595236071724272381965875766316456328562785427510762999856195) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_03ae80b0d449c849
  have hBridge17 : q11EdgeS003G029082F03AtanShifted.hi = N3.frac (29158372180374513159958257537799052330922683224899848674861200609831194509681028163400103939830214697071218764543662110332553283456480106209956006358205373) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99b7cf2340395818
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (29158372179993000866044516640074190237821950610504121637263326393567161929502592038473455598806595236071724272381965875766316456328562785427510762999856195 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (29158372179993000866044516640074190237821950610504121637263326393567161929502592038473455598806595236071724272381965875766316456328562785427510762999856195 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G029082F03AtanSeries.lo) = q11EdgeS003G029082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (29158372180374513159958257537799052330922683224899848674861200609831194509681028163400103939830214697071218764543662110332553283456480106209956006358205373 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (29158372180374513159958257537799052330922683224899848674861200609831194509681028163400103939830214697071218764543662110332553283456480106209956006358205373 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G029082F03AtanSeries.hi) = q11EdgeS003G029082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G029082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_145758d1ddbbe77b : q11EdgeS003G029082F03AtanPositive.lo = N3.frac (60048486210107979198386464128423802418132682920482154006380732537796330355370355919702341155504642377503165123987806459808621932205444923701063384684473433428151230827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd5b2b5a69499bf3 : q11EdgeS003G029082F03AtanPositive.hi = N3.frac (60048486210144363046196332545855390249697203037457114348642423037735396441845061797672441128835360433975935113393377774983047140530582768232484110181900915671277564818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F03AtanPositive_exact : atanP q11EdgeS003G029082F03AtanMagnitude = q11EdgeS003G029082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G029082F03AtanMagnitude q11EdgeS003G029082F03AtanReduced q11EdgeS003G029082F03AtanShifted q11EdgeS003G029082F03AtanPositive
    q11EdgeS003G029082F03AtanReduced_exact q11EdgeS003G029082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F03AtanMagnitude = N3.frac (30092986275079575750429) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (1 : Int) * 2095497579050000000000 < (30092986275079575750429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27997488696029575750428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G029082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G029082F03AtanShifted.lo = N3.frac (29158372179993000866044516640074190237821950610504121637263326393567161929502592038473455598806595236071724272381965875766316456328562785427510762999856195) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_03ae80b0d449c849
  have hBridge24 : q11EdgeS003G029082F03AtanShifted.hi = N3.frac (29158372180374513159958257537799052330922683224899848674861200609831194509681028163400103939830214697071218764543662110332553283456480106209956006358205373) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99b7cf2340395818
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (29158372180374513159958257537799052330922683224899848674861200609831194509681028163400103939830214697071218764543662110332553283456480106209956006358205373 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60048486210107979198386464128423802418132682920482154006380732537796330355370355919702341155504642377503165123987806459808621932205444923701063384684473433428151230827219 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082F03AtanShifted.hi) = N3.frac (60048486210107979198386464128423802418132682920482154006380732537796330355370355919702341155504642377503165123987806459808621932205444923701063384684473433428151230827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (29158372179993000866044516640074190237821950610504121637263326393567161929502592038473455598806595236071724272381965875766316456328562785427510762999856195 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60048486210144363046196332545855390249697203037457114348642423037735396441845061797672441128835360433975935113393377774983047140530582768232484110181900915671277564818733 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082F03AtanShifted.lo) = N3.frac (60048486210144363046196332545855390249697203037457114348642423037735396441845061797672441128835360433975935113393377774983047140530582768232484110181900915671277564818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G029082F03AtanPositive.lo = N3.frac (60048486210107979198386464128423802418132682920482154006380732537796330355370355919702341155504642377503165123987806459808621932205444923701063384684473433428151230827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_145758d1ddbbe77b
  have hBridge46 : q11EdgeS003G029082F03AtanPositive.hi = N3.frac (60048486210144363046196332545855390249697203037457114348642423037735396441845061797672441128835360433975935113393377774983047140530582768232484110181900915671277564818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd5b2b5a69499bf3
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60048486210107979198386464128423802418132682920482154006380732537796330355370355919702341155504642377503165123987806459808621932205444923701063384684473433428151230827219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60048486210107979198386464128423802418132682920482154006380732537796330355370355919702341155504642377503165123987806459808621932205444923701063384684473433428151230827219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082F03AtanShifted.hi) = q11EdgeS003G029082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60048486210144363046196332545855390249697203037457114348642423037735396441845061797672441128835360433975935113393377774983047140530582768232484110181900915671277564818733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60048486210144363046196332545855390249697203037457114348642423037735396441845061797672441128835360433975935113393377774983047140530582768232484110181900915671277564818733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082F03AtanShifted.lo) = q11EdgeS003G029082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G029082F03AtanValue_exact : atanI q11EdgeS003G029082F03AtanArgument = q11EdgeS003G029082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G029082F03AtanArgument q11EdgeS003G029082F03AtanMagnitude q11EdgeS003G029082F03AtanPositive q11EdgeS003G029082F03AtanValue
    q11EdgeS003G029082F03AtanMagnitude_exact q11EdgeS003G029082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F03AtanArgument = N3.frac (30092986275079575750429) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (0 : Int) * 2095497579050000000000 ≤ (30092986275079575750429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30092986275079575750429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G029082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082F03AtanPositive.lo = N3.frac (60048486210107979198386464128423802418132682920482154006380732537796330355370355919702341155504642377503165123987806459808621932205444923701063384684473433428151230827219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_145758d1ddbbe77b
  have hBridge10 : q11EdgeS003G029082F03AtanPositive.hi = N3.frac (60048486210144363046196332545855390249697203037457114348642423037735396441845061797672441128835360433975935113393377774983047140530582768232484110181900915671277564818733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd5b2b5a69499bf3
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1650668730412 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60048486210107979198386464128423802418132682920482154006380732537796330355370355919702341155504642377503165123987806459808621932205444923701063384684473433428151230827219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33268573717151077961242098765228576373781134690150384334728936065615283624757720935317022379865862514662615821099435047161965709272736485043109972260531749133473697234944 rfl
  have hInt13 : (60048486210107979198386464128423802418132682920482154006380732537796330355370355919702341155504642377503165123987806459808621932205444923701063384684473433428151230827219 : Int) * 1099511627776 < ((1650668730412 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6729766108337667301004030220665304868514503592187358026999270226672679390392172002160435657466047413414014681972923730672830113510848456929324794792268250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS003G029082F03AtanPositive.lo) = N3.frac (1650668730412) 1099511627776 := root129_rdn_cert (1650668730412 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1650668730414 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60048486210144363046196332545855390249697203037457114348642423037735396441845061797672441128835360433975935113393377774983047140530582768232484110181900915671277564818733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33274697621845008905574159583154321714922071361010048926518511326369157947347668332151562997824376657547976708712466440067387986811573412650033506864903023354471207927807 rfl
  have hInt17 : (60048486210144363046196332545855390249697203037457114348642423037735396441845061797672441128835360433975935113393377774983047140530582768232484110181900915671277564818733 : Int) * 1099511627776 ≤ (1650668730414 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6723642203643736356671969402739559527373566921327693435209694965918805067802224605325895039507533270528653794359892337767407835972011529322401260187896976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS003G029082F03AtanPositive.hi) = N3.frac (1650668730414) 1099511627776 := root129_rup_cert (1650668730414 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G029082F03AtanValue.lo = N3.frac (412667182603) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G029082F03AtanValue.hi = N3.frac (825334365207) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1650668730412 : Int) * 274877906944 = (412667182603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G029082F03AtanPositive.lo) = q11EdgeS003G029082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1650668730414 : Int) * 549755813888 = (825334365207 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G029082F03AtanPositive.hi) = q11EdgeS003G029082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G029082F03 : EV := ⟨⟨((5563407908877 : Rat) / 1099511627776), ((5563407908885 : Rat) / 1099511627776)⟩, ⟨((3879797842037 : Rat) / 2199023255552), ((3879797842039 : Rat) / 2199023255552)⟩, ⟨((412667182603 : Rat) / 274877906944), ((825334365207 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G029082F03AtU_exact : edge q11EdgeS003G029082F03U q11EdgeS003G029082Y = q11EdgeS003G029082F03 := by
  refine q11Edge082_exact q11EdgeS003G029082F03U q11EdgeS003G029082Y q11EdgeS003G029082F03LogArgument q11EdgeS003G029082F03AtanArgument q11EdgeS003G029082F03LogValue q11EdgeS003G029082F03AtanValue q11EdgeS003G029082F03
    q11EdgeS003G029082F03LogArgument_exact q11EdgeS003G029082F03AtanArgument_exact q11EdgeS003G029082F03LogValue_exact q11EdgeS003G029082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F03U = N3.frac (30092986275079575750429) (5167468587700631605000) := rfl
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
  have hInt18 : (0 : Int) * 5167468587700631605000 ≤ (30092986275079575750429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30092986275079575750429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G029082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1033493717540126321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033493717540126320 rfl
  have hInt22 : (0 : Int) * 1033493717540126321 ≤ (419099515810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419099515810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G029082F03LogValue.lo = N3.frac (3879797842037) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G029082F03LogValue.hi = N3.frac (3879797842039) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3879797842037 : Int) * (2199023255552 : Int) = (3879797842037 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F03LogValue.lo) = N3.frac (3879797842037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3879797842039 : Int) * (2199023255552 : Int) = (3879797842039 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F03LogValue.hi) = N3.frac (3879797842039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G029082F03AtanValue.lo = N3.frac (412667182603) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G029082F03AtanValue.hi = N3.frac (825334365207) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3879797842037 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1680774586485 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F03LogValue.lo) - (1 : Rat)) = N3.frac (1680774586485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2272676719337627707598744584192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30092986275079575750429 : Int) * (1680774586485 : Int) * (2272676719337627707598744584192000 : Int) = (10115905312519130878479307207270413 : Int) * 5167468587700631605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F03LogValue.lo) - (1 : Rat))) = N3.frac (10115905312519130878479307207270413) (2272676719337627707598744584192000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2219410858728152058201899008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (419099515810000000 : Int) * (412667182603 : Int) * (2219410858728152058201899008 : Int) = (1351161065778079339479921875 : Int) * 1033493717540126321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G029082Y * q11EdgeS003G029082F03AtanValue.lo) = N3.frac (1351161065778079339479921875) (2219410858728152058201899008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2272676719337627707598744584192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2219410858728152058201899008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2272676719337627707598744584192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((10115905312519130878479307207270413 : Int) * 2219410858728152058201899008 + (1351161065778079339479921875 : Int) * 2272676719337627707598744584192000) * (2272676719337627707598744584192000 : Int) = (11499494243875884122106747207270413 : Int) * 2272676719337627707598744584192000 * 2219410858728152058201899008 := rfl
  have hBridge57 : ((q11EdgeS003G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F03AtanValue.lo)) = N3.frac (11499494243875884122106747207270413) (2272676719337627707598744584192000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3879797842039 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1680774586487 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F03LogValue.hi) - (1 : Rat)) = N3.frac (1680774586487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (30092986275079575750429 : Int) * (1680774586487 : Int) * (11363383596688138537993722920960000 : Int) = (50579526562655840364946695187852923 : Int) * 5167468587700631605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F03LogValue.hi) - (1 : Rat))) = N3.frac (50579526562655840364946695187852923) (11363383596688138537993722920960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (419099515810000000 : Int) * (825334365207 : Int) * (4438821717456304116403798016 : Int) = (2702322131559432893927109375 : Int) * 1033493717540126321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G029082Y * q11EdgeS003G029082F03AtanValue.hi) = N3.frac (2702322131559432893927109375) (4438821717456304116403798016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50579526562655840364946695187852923 : Int) * 4438821717456304116403798016 + (2702322131559432893927109375 : Int) * 11363383596688138537993722920960000) * (11363383596688138537993722920960000 : Int) = (57497471219447988573400095187852923 : Int) * 11363383596688138537993722920960000 * 4438821717456304116403798016 := rfl
  have hBridge77 : ((q11EdgeS003G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F03AtanValue.hi)) = N3.frac (57497471219447988573400095187852923) (11363383596688138537993722920960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2272676719337627707598744584192000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5563407908877 : Int) * 2272676719337627707598744584192000 ≤ (11499494243875884122106747207270413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1123677134875558168390268761407488 rfl
  have hInt80 : (11499494243875884122106747207270413 : Int) * 1099511627776 < ((5563407908877 : Int)+1) * 2272676719337627707598744584192000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148999584462069539208475822784511 rfl
  have hBridge81 : (rdn ((q11EdgeS003G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F03AtanValue.lo))) = N3.frac (5563407908877) 1099511627776 := root129_rdn_cert (5563407908877 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11363383596688138537993722920960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5563407908885 : Int)-1) * 11363383596688138537993722920960000 < (57497471219447988573400095187852923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465972962035694493337856400949247 rfl
  have hInt84 : (57497471219447988573400095187852923 : Int) * 1099511627776 ≤ (5563407908885 : Int) * 11363383596688138537993722920960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9897410634652444044655866520010752 rfl
  have hBridge85 : (rup ((q11EdgeS003G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F03AtanValue.hi))) = N3.frac (5563407908885) 1099511627776 := root129_rup_cert (5563407908885 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G029082F03.g.lo = N3.frac (5563407908877) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5563407908877 : Int) * 1099511627776 = (5563407908877 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F03AtanValue.lo))) = q11EdgeS003G029082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G029082F03.g.hi = N3.frac (5563407908885) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5563407908885 : Int) * 1099511627776 = (5563407908885 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F03AtanValue.hi))) = q11EdgeS003G029082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G029082F03.l.lo = N3.frac (3879797842037) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3879797842037 : Int) * 2199023255552 = (3879797842037 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F03LogValue.lo) = q11EdgeS003G029082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G029082F03.l.hi = N3.frac (3879797842039) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3879797842039 : Int) * 2199023255552 = (3879797842039 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F03LogValue.hi) = q11EdgeS003G029082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G029082F03.a.lo = N3.frac (412667182603) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (412667182603 : Int) * 274877906944 = (412667182603 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G029082F03AtanValue.lo = q11EdgeS003G029082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G029082F03.a.hi = N3.frac (825334365207) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (825334365207 : Int) * 549755813888 = (825334365207 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G029082F03AtanValue.hi = q11EdgeS003G029082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G029082F03_exact : edge (q11EdgeS003G029082X + frequencyEdge 3) q11EdgeS003G029082Y = q11EdgeS003G029082F03 := by
  rw [q11EdgeS003G029082F03U_exact]
  exact q11EdgeS003G029082F03AtU_exact

end Li2Lean.P0.Q11Data
end
