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
def q11EdgeS003G029082F02U : Rat := ((24925517687378944145429 : Rat) / 5167468587700631605000)
def q11EdgeS003G029082F02LogArgument : Rat := ((625672542087644998966597378070800915101594041 : Rat) / 26702731604872760189284668915924876025000000)
def q11EdgeS003G029082F02AtanArgument : Rat := ((24925517687378944145429 : Rat) / 2095497579050000000000)
theorem q11EdgeS003G029082F02U_exact : q11EdgeS003G029082X + frequencyEdge 2 = q11EdgeS003G029082F02U := by
  have hBridge1 : q11EdgeS003G029082X = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12006846218127365132929 : Int) * 2 + (5 : Int) * 5167468587700631605000) * (5167468587700631605000 : Int) = (24925517687378944145429 : Int) * 5167468587700631605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G029082X + frequencyEdge 2) = N3.frac (24925517687378944145429) (5167468587700631605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G029082F02U = N3.frac (24925517687378944145429) (5167468587700631605000) := rfl
  have hInt9 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24925517687378944145429 : Int) * 5167468587700631605000 = (24925517687378944145429 : Int) * 5167468587700631605000 := rfl
  have hBridge12 : (q11EdgeS003G029082X + frequencyEdge 2) = q11EdgeS003G029082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G029082F02LogArgument_exact : q11EdgeS003G029082F02U ^ 2 + q11EdgeS003G029082Y ^ 2 = q11EdgeS003G029082F02LogArgument := by
  have hBridge1 : q11EdgeS003G029082F02U = N3.frac (24925517687378944145429) (5167468587700631605000) := rfl
  have hInt2 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24925517687378944145429 : Int) * (24925517687378944145429 : Int) * (26702731604872760189284668915924876025000000 : Int) = (621281431983840587967694878070800915101594041 : Int) * 5167468587700631605000 * 5167468587700631605000 := rfl
  have hBridge6 : (q11EdgeS003G029082F02U * q11EdgeS003G029082F02U) = N3.frac (621281431983840587967694878070800915101594041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F02U ^ 2) = (q11EdgeS003G029082F02U * q11EdgeS003G029082F02U) := pow_two q11EdgeS003G029082F02U
  have hBridge8 : (q11EdgeS003G029082F02U ^ 2) = N3.frac (621281431983840587967694878070800915101594041) (26702731604872760189284668915924876025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((621281431983840587967694878070800915101594041 : Int) * 1068109264194910407571386756636995041 + (175644404152176439956100000000000000 : Int) * 26702731604872760189284668915924876025000000) * (26702731604872760189284668915924876025000000 : Int) = (625672542087644998966597378070800915101594041 : Int) * 26702731604872760189284668915924876025000000 * 1068109264194910407571386756636995041 := rfl
  have hBridge21 : ((q11EdgeS003G029082F02U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = N3.frac (625672542087644998966597378070800915101594041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G029082F02LogArgument = N3.frac (625672542087644998966597378070800915101594041) (26702731604872760189284668915924876025000000) := rfl
  have hInt23 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (625672542087644998966597378070800915101594041 : Int) * 26702731604872760189284668915924876025000000 = (625672542087644998966597378070800915101594041 : Int) * 26702731604872760189284668915924876025000000 := rfl
  have hBridge26 : ((q11EdgeS003G029082F02U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = q11EdgeS003G029082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G029082F02AtanArgument_exact : q11EdgeS003G029082F02U / q11EdgeS003G029082Y = q11EdgeS003G029082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G029082F02U = N3.frac (24925517687378944145429) (5167468587700631605000) := rfl
  have hBridge2 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (419099515810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24925517687378944145429 : Int) * 1033493717540126321 * (2095497579050000000000 : Int) = (24925517687378944145429 : Int) * 5167468587700631605000 * (419099515810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G029082F02U / q11EdgeS003G029082Y) = N3.frac (24925517687378944145429) (2095497579050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G029082F02AtanArgument = N3.frac (24925517687378944145429) (2095497579050000000000) := rfl
  have hInt10 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24925517687378944145429 : Int) * 2095497579050000000000 = (24925517687378944145429 : Int) * 2095497579050000000000 := rfl
  have hBridge13 : (q11EdgeS003G029082F02U / q11EdgeS003G029082Y) = q11EdgeS003G029082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G029082F02LogK : Int := 5
def q11EdgeS003G029082F02LogDown : Rat := ((805084107809 : Rat) / 1099511627776)
def q11EdgeS003G029082F02LogUp : Rat := ((402542053905 : Rat) / 549755813888)
def q11EdgeS003G029082F02LogY : Rat := ((-294427519967 : Rat) / 1904595735585)
theorem q11EdgeS003G029082F02LogK_exact : logRed q11EdgeS003G029082F02LogArgument = q11EdgeS003G029082F02LogK := by
  have hBridge1 : q11EdgeS003G029082F02LogArgument = N3.frac (625672542087644998966597378070800915101594041) (26702731604872760189284668915924876025000000) := rfl
  have hInt2 : (26702731604872760189284668915924876025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1920890487155795069416159066906301260823561 : Int) * 625672542087644998966597378070800915101594041 + (-45008445276490954039679909319593128400367342 : Int) * 26702731604872760189284668915924876025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G029082F02LogArgument.num = (625672542087644998966597378070800915101594041 : Int) ∧ q11EdgeS003G029082F02LogArgument.den = (26702731604872760189284668915924876025000000 : Nat) := N3.canonical hInt2 (1920890487155795069416159066906301260823561) (-45008445276490954039679909319593128400367342) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 625672542087644998966597378070800915101594041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (625672542087644998966597378070800915101594041 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 625672542087644998966597378070800915101594041 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (625672542087644998966597378070800915101594041 : Int) * 1 * (427243705677964163028554702654798016400000000 : Int) = (625672542087644998966597378070800915101594041 : Int) * 26702731604872760189284668915924876025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G029082F02LogArgument / pow2z (4 : Int)) = N3.frac (625672542087644998966597378070800915101594041) (427243705677964163028554702654798016400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (427243705677964163028554702654798016400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427243705677964163028554702654798016399999999 rfl
  have hInt41 : (4 : Int) * 427243705677964163028554702654798016400000000 < (625672542087644998966597378070800915101594041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168042803551078344785573323593210679704782122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G029082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G029082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G029082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 625672542087644998966597378070800915101594041 : Int) - (Nat.log2 26702731604872760189284668915924876025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G029082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G029082F02LogDown_exact : rdn (q11EdgeS003G029082F02LogArgument / pow2z q11EdgeS003G029082F02LogK) = q11EdgeS003G029082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G029082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G029082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F02LogArgument = N3.frac (625672542087644998966597378070800915101594041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854487411355928326057109405309596032800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (625672542087644998966597378070800915101594041 : Int) * 1 * (854487411355928326057109405309596032800000000 : Int) = (625672542087644998966597378070800915101594041 : Int) * 26702731604872760189284668915924876025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F02LogArgument / pow2z q11EdgeS003G029082F02LogK) = N3.frac (625672542087644998966597378070800915101594041) (854487411355928326057109405309596032800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (854487411355928326057109405309596032800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (805084107809 : Int) * 854487411355928326057109405309596032800000000 ≤ (625672542087644998966597378070800915101594041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24890745550548659461311246390144297051682816 rfl
  have hInt18 : (625672542087644998966597378070800915101594041 : Int) * 1099511627776 < ((805084107809 : Int)+1) * 854487411355928326057109405309596032800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 829596665805379666595798158919451735748317183 rfl
  have hBridge19 : (rdn (q11EdgeS003G029082F02LogArgument / pow2z q11EdgeS003G029082F02LogK)) = N3.frac (805084107809) 1099511627776 := root129_rdn_cert (805084107809 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082F02LogDown = N3.frac (805084107809) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (805084107809 : Int) * 1099511627776 = (805084107809 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G029082F02LogArgument / pow2z q11EdgeS003G029082F02LogK)) = q11EdgeS003G029082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082F02LogUp_exact : rup (q11EdgeS003G029082F02LogArgument / pow2z q11EdgeS003G029082F02LogK) = q11EdgeS003G029082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G029082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G029082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F02LogArgument = N3.frac (625672542087644998966597378070800915101594041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854487411355928326057109405309596032800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (625672542087644998966597378070800915101594041 : Int) * 1 * (854487411355928326057109405309596032800000000 : Int) = (625672542087644998966597378070800915101594041 : Int) * 26702731604872760189284668915924876025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F02LogArgument / pow2z q11EdgeS003G029082F02LogK) = N3.frac (625672542087644998966597378070800915101594041) (854487411355928326057109405309596032800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (854487411355928326057109405309596032800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((805084107810 : Int)-1) * 854487411355928326057109405309596032800000000 < (625672542087644998966597378070800915101594041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24890745550548659461311246390144297051682815 rfl
  have hInt18 : (625672542087644998966597378070800915101594041 : Int) * 1099511627776 ≤ (805084107810 : Int) * 854487411355928326057109405309596032800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 829596665805379666595798158919451735748317184 rfl
  have hBridge19 : (rup (q11EdgeS003G029082F02LogArgument / pow2z q11EdgeS003G029082F02LogK)) = N3.frac (805084107810) 1099511627776 := root129_rup_cert (805084107810 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082F02LogUp = N3.frac (402542053905) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (805084107810 : Int) * 549755813888 = (402542053905 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G029082F02LogArgument / pow2z q11EdgeS003G029082F02LogK)) = q11EdgeS003G029082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082F02LogY_exact : logCoordinate q11EdgeS003G029082F02LogDown = q11EdgeS003G029082F02LogY := by
  have hBridge1 : q11EdgeS003G029082F02LogDown = N3.frac (805084107809) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((805084107809 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-294427519967 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G029082F02LogDown - (1 : Rat)) = N3.frac (-294427519967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((805084107809 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1904595735585 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G029082F02LogDown + (1 : Rat)) = N3.frac (1904595735585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-294427519967 : Int) * 1099511627776 * (1904595735585 : Int) = (-294427519967 : Int) * 1099511627776 * (1904595735585 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G029082F02LogDown - (1 : Rat)) / (q11EdgeS003G029082F02LogDown + (1 : Rat))) = N3.frac (-294427519967) (1904595735585) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G029082F02LogDown = ((q11EdgeS003G029082F02LogDown - (1 : Rat)) / (q11EdgeS003G029082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G029082F02LogDown = N3.frac (-294427519967) (1904595735585) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G029082F02LogY = N3.frac (-294427519967) (1904595735585) := rfl
  have hInt23 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-294427519967 : Int) * 1904595735585 = (-294427519967 : Int) * 1904595735585 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G029082F02LogDown = q11EdgeS003G029082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G029082F02LogH0 : Rat := ((257960293961364142272940960016628568971094236056323206238563709245716933984012965116023715363372679802660568449454461579212 : Rat) / 255892169912315244133095939592880450078965021911072448879188969961169613257687322891959094245787548974158693244289619140625)
def q11EdgeS003G029082F02LogH1 : Rat := ((23857217129647805594018728976143380433617163653323487794549286798178259716217242931405100564933883 : Rat) / 70542586898991502020903248512779372053117088338815854721159213711320948648023671875050128794140625)
def q11EdgeS003G029082F02LogH2 : Rat := ((3956986201816342330591506909777659549948236644523978878220727885838117472 : Rat) / 19446693379117251062076806981177264189082656193676746674987166315297140625)
def q11EdgeS003G029082F02LogH3 : Rat := ((5462521465512120254735377113378804378642528711061 : Rat) / 37526511289702426699938462359411478911472155544375)
def q11EdgeS003G029082F02LogH4 : Rat := ((502253359959500040016596 : Rat) / 4433592675121582176468275)
def q11EdgeS003G029082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082F02LogP1 : Rat := ((86687564513918183681089 : Rat) / 3627484916008567235292225)
def q11EdgeS003G029082F02LogP2 : Rat := ((7514733841354727141348216072461532146456225921 : Rat) / 13158646815869682089588811476676752345581145450625)
def q11EdgeS003G029082F02LogP3 : Rat := ((651433974677362122363994715284246833708523532404772426455545999307969 : Rat) / 47732792839651434425097617135616921191384701566297469111332135501183890625)
def q11EdgeS003G029082F02LogP4 : Rat := ((56471224706401973387947090714222644848158249002064740733707287064522895796968055022992298241 : Rat) / 173149986024797323142217064531367549584923762286184370679208979109605964863330830966032134312890625)
def q11EdgeS003G029082F02LogP5 : Rat := ((4895352934916191509154700850109717848336958457773408525086585865472408682503972085126160647195175686563617519664449 : Rat) / 628098962512046508326690033546161104739277781054450556339827471722870868905232519825717776785114892936571337963256337890625)
def q11EdgeS003G029082F02LogP6 : Rat := ((424366223363946074876122148598686258575259974433950530987952051730275982498479147658190080606718861879367898049500024011084092626906904961 : Rat) / 2278419512273079248844179608984080398332941104094157903103539798997811464805656171673243443553879903797833474330468174274626642960760972011962890625)
theorem q11EdgeS003G029082F02LogH6_exact : hsum (q11EdgeS003G029082F02LogY ^ 2) 6 0 = q11EdgeS003G029082F02LogH6 := by
  have hBridge1 : q11EdgeS003G029082F02LogY = N3.frac (-294427519967) (1904595735585) := rfl
  have hInt2 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294427519967 : Int) * (-294427519967 : Int) * (3627484916008567235292225 : Int) = (86687564513918183681089 : Int) * 1904595735585 * 1904595735585 := rfl
  have hBridge6 : (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) = N3.frac (86687564513918183681089) (3627484916008567235292225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F02LogY ^ 2) = (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) := pow_two q11EdgeS003G029082F02LogY
  have hBridge8 : (q11EdgeS003G029082F02LogY ^ 2) = N3.frac (86687564513918183681089) (3627484916008567235292225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G029082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G029082F02LogH5_exact : hsum (q11EdgeS003G029082F02LogY ^ 2) 5 1 = q11EdgeS003G029082F02LogH5 := by
  have hBridge1 : q11EdgeS003G029082F02LogY = N3.frac (-294427519967) (1904595735585) := rfl
  have hInt2 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294427519967 : Int) * (-294427519967 : Int) * (3627484916008567235292225 : Int) = (86687564513918183681089 : Int) * 1904595735585 * 1904595735585 := rfl
  have hBridge6 : (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) = N3.frac (86687564513918183681089) (3627484916008567235292225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F02LogY ^ 2) = (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) := pow_two q11EdgeS003G029082F02LogY
  have hBridge8 : (q11EdgeS003G029082F02LogY ^ 2) = N3.frac (86687564513918183681089) (3627484916008567235292225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86687564513918183681089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3627484916008567235292225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G029082F02LogY ^ 2) * q11EdgeS003G029082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082F02LogY ^ 2) * q11EdgeS003G029082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082F02LogY ^ 2) * q11EdgeS003G029082F02LogH6)) = q11EdgeS003G029082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F02LogY ^ 2) 5 0 q11EdgeS003G029082F02LogH6 q11EdgeS003G029082F02LogH5 q11EdgeS003G029082F02LogH6_exact hBridge32
theorem q11EdgeS003G029082F02LogH4_exact : hsum (q11EdgeS003G029082F02LogY ^ 2) 4 2 = q11EdgeS003G029082F02LogH4 := by
  have hBridge1 : q11EdgeS003G029082F02LogY = N3.frac (-294427519967) (1904595735585) := rfl
  have hInt2 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294427519967 : Int) * (-294427519967 : Int) * (3627484916008567235292225 : Int) = (86687564513918183681089 : Int) * 1904595735585 * 1904595735585 := rfl
  have hBridge6 : (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) = N3.frac (86687564513918183681089) (3627484916008567235292225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F02LogY ^ 2) = (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) := pow_two q11EdgeS003G029082F02LogY
  have hBridge8 : (q11EdgeS003G029082F02LogY ^ 2) = N3.frac (86687564513918183681089) (3627484916008567235292225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F02LogH4 = N3.frac (502253359959500040016596) (4433592675121582176468275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39902334076094239588214475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86687564513918183681089 : Int) * (1 : Int) * (39902334076094239588214475 : Int) = (86687564513918183681089 : Int) * 3627484916008567235292225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G029082F02LogY ^ 2) * q11EdgeS003G029082F02LogH5) = N3.frac (86687564513918183681089) (39902334076094239588214475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39902334076094239588214475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4433592675121582176468275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39902334076094239588214475 + (86687564513918183681089 : Int) * 9) * (4433592675121582176468275 : Int) = (502253359959500040016596 : Int) * 9 * 39902334076094239588214475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082F02LogY ^ 2) * q11EdgeS003G029082F02LogH5)) = N3.frac (502253359959500040016596) (4433592675121582176468275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4433592675121582176468275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4433592675121582176468275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (502253359959500040016596 : Int) * 4433592675121582176468275 = (502253359959500040016596 : Int) * 4433592675121582176468275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082F02LogY ^ 2) * q11EdgeS003G029082F02LogH5)) = q11EdgeS003G029082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F02LogY ^ 2) 4 1 q11EdgeS003G029082F02LogH5 q11EdgeS003G029082F02LogH4 q11EdgeS003G029082F02LogH5_exact hBridge32
theorem q11EdgeS003G029082F02LogH3_exact : hsum (q11EdgeS003G029082F02LogY ^ 2) 3 3 = q11EdgeS003G029082F02LogH3 := by
  have hBridge1 : q11EdgeS003G029082F02LogY = N3.frac (-294427519967) (1904595735585) := rfl
  have hInt2 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294427519967 : Int) * (-294427519967 : Int) * (3627484916008567235292225 : Int) = (86687564513918183681089 : Int) * 1904595735585 * 1904595735585 := rfl
  have hBridge6 : (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) = N3.frac (86687564513918183681089) (3627484916008567235292225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F02LogY ^ 2) = (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) := pow_two q11EdgeS003G029082F02LogY
  have hBridge8 : (q11EdgeS003G029082F02LogY ^ 2) = N3.frac (86687564513918183681089) (3627484916008567235292225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F02LogH3 = N3.frac (5462521465512120254735377113378804378642528711061) (37526511289702426699938462359411478911472155544375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F02LogH4 = N3.frac (502253359959500040016596) (4433592675121582176468275) := rfl
  have hInt19 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4433592675121582176468275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5360930184243203814276923194201639844496022220625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86687564513918183681089 : Int) * (502253359959500040016596 : Int) * (5360930184243203814276923194201639844496022220625 : Int) = (14513040181273777208350559882452076306643784348 : Int) * 3627484916008567235292225 * 4433592675121582176468275 := rfl
  have hBridge23 : ((q11EdgeS003G029082F02LogY ^ 2) * q11EdgeS003G029082F02LogH4) = N3.frac (14513040181273777208350559882452076306643784348) (5360930184243203814276923194201639844496022220625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5360930184243203814276923194201639844496022220625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37526511289702426699938462359411478911472155544375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5360930184243203814276923194201639844496022220625 + (14513040181273777208350559882452076306643784348 : Int) * 7) * (37526511289702426699938462359411478911472155544375 : Int) = (5462521465512120254735377113378804378642528711061 : Int) * 7 * 5360930184243203814276923194201639844496022220625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082F02LogY ^ 2) * q11EdgeS003G029082F02LogH4)) = N3.frac (5462521465512120254735377113378804378642528711061) (37526511289702426699938462359411478911472155544375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37526511289702426699938462359411478911472155544375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37526511289702426699938462359411478911472155544375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5462521465512120254735377113378804378642528711061 : Int) * 37526511289702426699938462359411478911472155544375 = (5462521465512120254735377113378804378642528711061 : Int) * 37526511289702426699938462359411478911472155544375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082F02LogY ^ 2) * q11EdgeS003G029082F02LogH4)) = q11EdgeS003G029082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F02LogY ^ 2) 3 2 q11EdgeS003G029082F02LogH4 q11EdgeS003G029082F02LogH3 q11EdgeS003G029082F02LogH4_exact hBridge32
theorem q11EdgeS003G029082F02LogH2_exact : hsum (q11EdgeS003G029082F02LogY ^ 2) 2 4 = q11EdgeS003G029082F02LogH2 := by
  have hBridge1 : q11EdgeS003G029082F02LogY = N3.frac (-294427519967) (1904595735585) := rfl
  have hInt2 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294427519967 : Int) * (-294427519967 : Int) * (3627484916008567235292225 : Int) = (86687564513918183681089 : Int) * 1904595735585 * 1904595735585 := rfl
  have hBridge6 : (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) = N3.frac (86687564513918183681089) (3627484916008567235292225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F02LogY ^ 2) = (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) := pow_two q11EdgeS003G029082F02LogY
  have hBridge8 : (q11EdgeS003G029082F02LogY ^ 2) = N3.frac (86687564513918183681089) (3627484916008567235292225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F02LogH2 = N3.frac (3956986201816342330591506909777659549948236644523978878220727885838117472) (19446693379117251062076806981177264189082656193676746674987166315297140625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F02LogH3 = N3.frac (5462521465512120254735377113378804378642528711061) (37526511289702426699938462359411478911472155544375) := rfl
  have hInt19 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37526511289702426699938462359411478911472155544375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19446693379117251062076806981177264189082656193676746674987166315297140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86687564513918183681089 : Int) * (5462521465512120254735377113378804378642528711061 : Int) * (19446693379117251062076806981177264189082656193676746674987166315297140625 : Int) = (67647525992892118176145513542206712131705405788629543223294622778689347 : Int) * 3627484916008567235292225 * 37526511289702426699938462359411478911472155544375 := rfl
  have hBridge23 : ((q11EdgeS003G029082F02LogY ^ 2) * q11EdgeS003G029082F02LogH3) = N3.frac (67647525992892118176145513542206712131705405788629543223294622778689347) (19446693379117251062076806981177264189082656193676746674987166315297140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19446693379117251062076806981177264189082656193676746674987166315297140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19446693379117251062076806981177264189082656193676746674987166315297140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19446693379117251062076806981177264189082656193676746674987166315297140625 + (67647525992892118176145513542206712131705405788629543223294622778689347 : Int) * 5) * (19446693379117251062076806981177264189082656193676746674987166315297140625 : Int) = (3956986201816342330591506909777659549948236644523978878220727885838117472 : Int) * 5 * 19446693379117251062076806981177264189082656193676746674987166315297140625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082F02LogY ^ 2) * q11EdgeS003G029082F02LogH3)) = N3.frac (3956986201816342330591506909777659549948236644523978878220727885838117472) (19446693379117251062076806981177264189082656193676746674987166315297140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19446693379117251062076806981177264189082656193676746674987166315297140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19446693379117251062076806981177264189082656193676746674987166315297140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3956986201816342330591506909777659549948236644523978878220727885838117472 : Int) * 19446693379117251062076806981177264189082656193676746674987166315297140625 = (3956986201816342330591506909777659549948236644523978878220727885838117472 : Int) * 19446693379117251062076806981177264189082656193676746674987166315297140625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082F02LogY ^ 2) * q11EdgeS003G029082F02LogH3)) = q11EdgeS003G029082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F02LogY ^ 2) 2 3 q11EdgeS003G029082F02LogH3 q11EdgeS003G029082F02LogH2 q11EdgeS003G029082F02LogH3_exact hBridge32
theorem q11EdgeS003G029082F02LogH1_exact : hsum (q11EdgeS003G029082F02LogY ^ 2) 1 5 = q11EdgeS003G029082F02LogH1 := by
  have hBridge1 : q11EdgeS003G029082F02LogY = N3.frac (-294427519967) (1904595735585) := rfl
  have hInt2 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294427519967 : Int) * (-294427519967 : Int) * (3627484916008567235292225 : Int) = (86687564513918183681089 : Int) * 1904595735585 * 1904595735585 := rfl
  have hBridge6 : (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) = N3.frac (86687564513918183681089) (3627484916008567235292225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F02LogY ^ 2) = (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) := pow_two q11EdgeS003G029082F02LogY
  have hBridge8 : (q11EdgeS003G029082F02LogY ^ 2) = N3.frac (86687564513918183681089) (3627484916008567235292225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F02LogH1 = N3.frac (23857217129647805594018728976143380433617163653323487794549286798178259716217242931405100564933883) (70542586898991502020903248512779372053117088338815854721159213711320948648023671875050128794140625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F02LogH2 = N3.frac (3956986201816342330591506909777659549948236644523978878220727885838117472) (19446693379117251062076806981177264189082656193676746674987166315297140625) := rfl
  have hInt19 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19446693379117251062076806981177264189082656193676746674987166315297140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70542586898991502020903248512779372053117088338815854721159213711320948648023671875050128794140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86687564513918183681089 : Int) * (3956986201816342330591506909777659549948236644523978878220727885838117472 : Int) * (70542586898991502020903248512779372053117088338815854721159213711320948648023671875050128794140625 : Int) = (343021496650638253717646138550256415911467540384869554162882227737943500209352306388390966887008 : Int) * 3627484916008567235292225 * 19446693379117251062076806981177264189082656193676746674987166315297140625 := rfl
  have hBridge23 : ((q11EdgeS003G029082F02LogY ^ 2) * q11EdgeS003G029082F02LogH2) = N3.frac (343021496650638253717646138550256415911467540384869554162882227737943500209352306388390966887008) (70542586898991502020903248512779372053117088338815854721159213711320948648023671875050128794140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70542586898991502020903248512779372053117088338815854721159213711320948648023671875050128794140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70542586898991502020903248512779372053117088338815854721159213711320948648023671875050128794140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70542586898991502020903248512779372053117088338815854721159213711320948648023671875050128794140625 + (343021496650638253717646138550256415911467540384869554162882227737943500209352306388390966887008 : Int) * 3) * (70542586898991502020903248512779372053117088338815854721159213711320948648023671875050128794140625 : Int) = (23857217129647805594018728976143380433617163653323487794549286798178259716217242931405100564933883 : Int) * 3 * 70542586898991502020903248512779372053117088338815854721159213711320948648023671875050128794140625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082F02LogY ^ 2) * q11EdgeS003G029082F02LogH2)) = N3.frac (23857217129647805594018728976143380433617163653323487794549286798178259716217242931405100564933883) (70542586898991502020903248512779372053117088338815854721159213711320948648023671875050128794140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70542586898991502020903248512779372053117088338815854721159213711320948648023671875050128794140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70542586898991502020903248512779372053117088338815854721159213711320948648023671875050128794140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23857217129647805594018728976143380433617163653323487794549286798178259716217242931405100564933883 : Int) * 70542586898991502020903248512779372053117088338815854721159213711320948648023671875050128794140625 = (23857217129647805594018728976143380433617163653323487794549286798178259716217242931405100564933883 : Int) * 70542586898991502020903248512779372053117088338815854721159213711320948648023671875050128794140625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082F02LogY ^ 2) * q11EdgeS003G029082F02LogH2)) = q11EdgeS003G029082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F02LogY ^ 2) 1 4 q11EdgeS003G029082F02LogH2 q11EdgeS003G029082F02LogH1 q11EdgeS003G029082F02LogH2_exact hBridge32
theorem q11EdgeS003G029082F02LogH0_exact : hsum (q11EdgeS003G029082F02LogY ^ 2) 0 6 = q11EdgeS003G029082F02LogH0 := by
  have hBridge1 : q11EdgeS003G029082F02LogY = N3.frac (-294427519967) (1904595735585) := rfl
  have hInt2 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-294427519967 : Int) * (-294427519967 : Int) * (3627484916008567235292225 : Int) = (86687564513918183681089 : Int) * 1904595735585 * 1904595735585 := rfl
  have hBridge6 : (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) = N3.frac (86687564513918183681089) (3627484916008567235292225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F02LogY ^ 2) = (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) := pow_two q11EdgeS003G029082F02LogY
  have hBridge8 : (q11EdgeS003G029082F02LogY ^ 2) = N3.frac (86687564513918183681089) (3627484916008567235292225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F02LogH0 = N3.frac (257960293961364142272940960016628568971094236056323206238563709245716933984012965116023715363372679802660568449454461579212) (255892169912315244133095939592880450078965021911072448879188969961169613257687322891959094245787548974158693244289619140625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F02LogH1 = N3.frac (23857217129647805594018728976143380433617163653323487794549286798178259716217242931405100564933883) (70542586898991502020903248512779372053117088338815854721159213711320948648023671875050128794140625) := rfl
  have hInt19 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70542586898991502020903248512779372053117088338815854721159213711320948648023671875050128794140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (255892169912315244133095939592880450078965021911072448879188969961169613257687322891959094245787548974158693244289619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86687564513918183681089 : Int) * (23857217129647805594018728976143380433617163653323487794549286798178259716217242931405100564933883 : Int) * (255892169912315244133095939592880450078965021911072448879188969961169613257687322891959094245787548974158693244289619140625 : Int) = (2068124049048898139845020423748118892129214145250757359374739284547320726325642224064621117585130828501875205164842438587 : Int) * 3627484916008567235292225 * 70542586898991502020903248512779372053117088338815854721159213711320948648023671875050128794140625 := rfl
  have hBridge23 : ((q11EdgeS003G029082F02LogY ^ 2) * q11EdgeS003G029082F02LogH1) = N3.frac (2068124049048898139845020423748118892129214145250757359374739284547320726325642224064621117585130828501875205164842438587) (255892169912315244133095939592880450078965021911072448879188969961169613257687322891959094245787548974158693244289619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (255892169912315244133095939592880450078965021911072448879188969961169613257687322891959094245787548974158693244289619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (255892169912315244133095939592880450078965021911072448879188969961169613257687322891959094245787548974158693244289619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 255892169912315244133095939592880450078965021911072448879188969961169613257687322891959094245787548974158693244289619140625 + (2068124049048898139845020423748118892129214145250757359374739284547320726325642224064621117585130828501875205164842438587 : Int) * 1) * (255892169912315244133095939592880450078965021911072448879188969961169613257687322891959094245787548974158693244289619140625 : Int) = (257960293961364142272940960016628568971094236056323206238563709245716933984012965116023715363372679802660568449454461579212 : Int) * 1 * 255892169912315244133095939592880450078965021911072448879188969961169613257687322891959094245787548974158693244289619140625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082F02LogY ^ 2) * q11EdgeS003G029082F02LogH1)) = N3.frac (257960293961364142272940960016628568971094236056323206238563709245716933984012965116023715363372679802660568449454461579212) (255892169912315244133095939592880450078965021911072448879188969961169613257687322891959094245787548974158693244289619140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (255892169912315244133095939592880450078965021911072448879188969961169613257687322891959094245787548974158693244289619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (255892169912315244133095939592880450078965021911072448879188969961169613257687322891959094245787548974158693244289619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (257960293961364142272940960016628568971094236056323206238563709245716933984012965116023715363372679802660568449454461579212 : Int) * 255892169912315244133095939592880450078965021911072448879188969961169613257687322891959094245787548974158693244289619140625 = (257960293961364142272940960016628568971094236056323206238563709245716933984012965116023715363372679802660568449454461579212 : Int) * 255892169912315244133095939592880450078965021911072448879188969961169613257687322891959094245787548974158693244289619140625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082F02LogY ^ 2) * q11EdgeS003G029082F02LogH1)) = q11EdgeS003G029082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F02LogY ^ 2) 0 5 q11EdgeS003G029082F02LogH1 q11EdgeS003G029082F02LogH0 q11EdgeS003G029082F02LogH1_exact hBridge32
theorem q11EdgeS003G029082F02LogP0_exact : (q11EdgeS003G029082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G029082F02LogP0 := by
  have hBridge1 : q11EdgeS003G029082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G029082F02LogP1_exact : (q11EdgeS003G029082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G029082F02LogP1 := by
  have hBridge1 : q11EdgeS003G029082F02LogP1 = N3.frac (86687564513918183681089) (3627484916008567235292225) := rfl
  have hBridge2 : q11EdgeS003G029082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082F02LogY = N3.frac (-294427519967) (1904595735585) := rfl
  have hInt4 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-294427519967 : Int) * (-294427519967 : Int) * (3627484916008567235292225 : Int) = (86687564513918183681089 : Int) * 1904595735585 * 1904595735585 := rfl
  have hBridge8 : (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) = N3.frac (86687564513918183681089) (3627484916008567235292225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F02LogY ^ 2) = (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) := pow_two q11EdgeS003G029082F02LogY
  have hBridge10 : (q11EdgeS003G029082F02LogY ^ 2) = N3.frac (86687564513918183681089) (3627484916008567235292225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (86687564513918183681089 : Int) * (3627484916008567235292225 : Int) = (86687564513918183681089 : Int) * 1 * 3627484916008567235292225 := rfl
  have hBridge15 : (q11EdgeS003G029082F02LogP0 * (q11EdgeS003G029082F02LogY ^ 2)) = N3.frac (86687564513918183681089) (3627484916008567235292225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86687564513918183681089 : Int) * 3627484916008567235292225 = (86687564513918183681089 : Int) * 3627484916008567235292225 := rfl
  have hBridge19 : (q11EdgeS003G029082F02LogP0 * (q11EdgeS003G029082F02LogY ^ 2)) = q11EdgeS003G029082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F02LogY ^ 2) 0 q11EdgeS003G029082F02LogP0 q11EdgeS003G029082F02LogP1 q11EdgeS003G029082F02LogP0_exact hBridge19
theorem q11EdgeS003G029082F02LogP2_exact : (q11EdgeS003G029082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G029082F02LogP2 := by
  have hBridge1 : q11EdgeS003G029082F02LogP2 = N3.frac (7514733841354727141348216072461532146456225921) (13158646815869682089588811476676752345581145450625) := rfl
  have hBridge2 : q11EdgeS003G029082F02LogP1 = N3.frac (86687564513918183681089) (3627484916008567235292225) := rfl
  have hBridge3 : q11EdgeS003G029082F02LogY = N3.frac (-294427519967) (1904595735585) := rfl
  have hInt4 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-294427519967 : Int) * (-294427519967 : Int) * (3627484916008567235292225 : Int) = (86687564513918183681089 : Int) * 1904595735585 * 1904595735585 := rfl
  have hBridge8 : (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) = N3.frac (86687564513918183681089) (3627484916008567235292225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F02LogY ^ 2) = (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) := pow_two q11EdgeS003G029082F02LogY
  have hBridge10 : (q11EdgeS003G029082F02LogY ^ 2) = N3.frac (86687564513918183681089) (3627484916008567235292225) := hBridge9.trans hBridge8
  have hInt11 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13158646815869682089588811476676752345581145450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86687564513918183681089 : Int) * (86687564513918183681089 : Int) * (13158646815869682089588811476676752345581145450625 : Int) = (7514733841354727141348216072461532146456225921 : Int) * 3627484916008567235292225 * 3627484916008567235292225 := rfl
  have hBridge15 : (q11EdgeS003G029082F02LogP1 * (q11EdgeS003G029082F02LogY ^ 2)) = N3.frac (7514733841354727141348216072461532146456225921) (13158646815869682089588811476676752345581145450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13158646815869682089588811476676752345581145450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13158646815869682089588811476676752345581145450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7514733841354727141348216072461532146456225921 : Int) * 13158646815869682089588811476676752345581145450625 = (7514733841354727141348216072461532146456225921 : Int) * 13158646815869682089588811476676752345581145450625 := rfl
  have hBridge19 : (q11EdgeS003G029082F02LogP1 * (q11EdgeS003G029082F02LogY ^ 2)) = q11EdgeS003G029082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F02LogY ^ 2) 1 q11EdgeS003G029082F02LogP1 q11EdgeS003G029082F02LogP2 q11EdgeS003G029082F02LogP1_exact hBridge19
theorem q11EdgeS003G029082F02LogP3_exact : (q11EdgeS003G029082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G029082F02LogP3 := by
  have hBridge1 : q11EdgeS003G029082F02LogP3 = N3.frac (651433974677362122363994715284246833708523532404772426455545999307969) (47732792839651434425097617135616921191384701566297469111332135501183890625) := rfl
  have hBridge2 : q11EdgeS003G029082F02LogP2 = N3.frac (7514733841354727141348216072461532146456225921) (13158646815869682089588811476676752345581145450625) := rfl
  have hBridge3 : q11EdgeS003G029082F02LogY = N3.frac (-294427519967) (1904595735585) := rfl
  have hInt4 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-294427519967 : Int) * (-294427519967 : Int) * (3627484916008567235292225 : Int) = (86687564513918183681089 : Int) * 1904595735585 * 1904595735585 := rfl
  have hBridge8 : (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) = N3.frac (86687564513918183681089) (3627484916008567235292225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F02LogY ^ 2) = (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) := pow_two q11EdgeS003G029082F02LogY
  have hBridge10 : (q11EdgeS003G029082F02LogY ^ 2) = N3.frac (86687564513918183681089) (3627484916008567235292225) := hBridge9.trans hBridge8
  have hInt11 : (13158646815869682089588811476676752345581145450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (47732792839651434425097617135616921191384701566297469111332135501183890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7514733841354727141348216072461532146456225921 : Int) * (86687564513918183681089 : Int) * (47732792839651434425097617135616921191384701566297469111332135501183890625 : Int) = (651433974677362122363994715284246833708523532404772426455545999307969 : Int) * 13158646815869682089588811476676752345581145450625 * 3627484916008567235292225 := rfl
  have hBridge15 : (q11EdgeS003G029082F02LogP2 * (q11EdgeS003G029082F02LogY ^ 2)) = N3.frac (651433974677362122363994715284246833708523532404772426455545999307969) (47732792839651434425097617135616921191384701566297469111332135501183890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47732792839651434425097617135616921191384701566297469111332135501183890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (47732792839651434425097617135616921191384701566297469111332135501183890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (651433974677362122363994715284246833708523532404772426455545999307969 : Int) * 47732792839651434425097617135616921191384701566297469111332135501183890625 = (651433974677362122363994715284246833708523532404772426455545999307969 : Int) * 47732792839651434425097617135616921191384701566297469111332135501183890625 := rfl
  have hBridge19 : (q11EdgeS003G029082F02LogP2 * (q11EdgeS003G029082F02LogY ^ 2)) = q11EdgeS003G029082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F02LogY ^ 2) 2 q11EdgeS003G029082F02LogP2 q11EdgeS003G029082F02LogP3 q11EdgeS003G029082F02LogP2_exact hBridge19
theorem q11EdgeS003G029082F02LogP4_exact : (q11EdgeS003G029082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G029082F02LogP4 := by
  have hBridge1 : q11EdgeS003G029082F02LogP4 = N3.frac (56471224706401973387947090714222644848158249002064740733707287064522895796968055022992298241) (173149986024797323142217064531367549584923762286184370679208979109605964863330830966032134312890625) := rfl
  have hBridge2 : q11EdgeS003G029082F02LogP3 = N3.frac (651433974677362122363994715284246833708523532404772426455545999307969) (47732792839651434425097617135616921191384701566297469111332135501183890625) := rfl
  have hBridge3 : q11EdgeS003G029082F02LogY = N3.frac (-294427519967) (1904595735585) := rfl
  have hInt4 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-294427519967 : Int) * (-294427519967 : Int) * (3627484916008567235292225 : Int) = (86687564513918183681089 : Int) * 1904595735585 * 1904595735585 := rfl
  have hBridge8 : (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) = N3.frac (86687564513918183681089) (3627484916008567235292225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F02LogY ^ 2) = (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) := pow_two q11EdgeS003G029082F02LogY
  have hBridge10 : (q11EdgeS003G029082F02LogY ^ 2) = N3.frac (86687564513918183681089) (3627484916008567235292225) := hBridge9.trans hBridge8
  have hInt11 : (47732792839651434425097617135616921191384701566297469111332135501183890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (173149986024797323142217064531367549584923762286184370679208979109605964863330830966032134312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (651433974677362122363994715284246833708523532404772426455545999307969 : Int) * (86687564513918183681089 : Int) * (173149986024797323142217064531367549584923762286184370679208979109605964863330830966032134312890625 : Int) = (56471224706401973387947090714222644848158249002064740733707287064522895796968055022992298241 : Int) * 47732792839651434425097617135616921191384701566297469111332135501183890625 * 3627484916008567235292225 := rfl
  have hBridge15 : (q11EdgeS003G029082F02LogP3 * (q11EdgeS003G029082F02LogY ^ 2)) = N3.frac (56471224706401973387947090714222644848158249002064740733707287064522895796968055022992298241) (173149986024797323142217064531367549584923762286184370679208979109605964863330830966032134312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (173149986024797323142217064531367549584923762286184370679208979109605964863330830966032134312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (173149986024797323142217064531367549584923762286184370679208979109605964863330830966032134312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56471224706401973387947090714222644848158249002064740733707287064522895796968055022992298241 : Int) * 173149986024797323142217064531367549584923762286184370679208979109605964863330830966032134312890625 = (56471224706401973387947090714222644848158249002064740733707287064522895796968055022992298241 : Int) * 173149986024797323142217064531367549584923762286184370679208979109605964863330830966032134312890625 := rfl
  have hBridge19 : (q11EdgeS003G029082F02LogP3 * (q11EdgeS003G029082F02LogY ^ 2)) = q11EdgeS003G029082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F02LogY ^ 2) 3 q11EdgeS003G029082F02LogP3 q11EdgeS003G029082F02LogP4 q11EdgeS003G029082F02LogP3_exact hBridge19
theorem q11EdgeS003G029082F02LogP5_exact : (q11EdgeS003G029082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G029082F02LogP5 := by
  have hBridge1 : q11EdgeS003G029082F02LogP5 = N3.frac (4895352934916191509154700850109717848336958457773408525086585865472408682503972085126160647195175686563617519664449) (628098962512046508326690033546161104739277781054450556339827471722870868905232519825717776785114892936571337963256337890625) := rfl
  have hBridge2 : q11EdgeS003G029082F02LogP4 = N3.frac (56471224706401973387947090714222644848158249002064740733707287064522895796968055022992298241) (173149986024797323142217064531367549584923762286184370679208979109605964863330830966032134312890625) := rfl
  have hBridge3 : q11EdgeS003G029082F02LogY = N3.frac (-294427519967) (1904595735585) := rfl
  have hInt4 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-294427519967 : Int) * (-294427519967 : Int) * (3627484916008567235292225 : Int) = (86687564513918183681089 : Int) * 1904595735585 * 1904595735585 := rfl
  have hBridge8 : (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) = N3.frac (86687564513918183681089) (3627484916008567235292225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F02LogY ^ 2) = (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) := pow_two q11EdgeS003G029082F02LogY
  have hBridge10 : (q11EdgeS003G029082F02LogY ^ 2) = N3.frac (86687564513918183681089) (3627484916008567235292225) := hBridge9.trans hBridge8
  have hInt11 : (173149986024797323142217064531367549584923762286184370679208979109605964863330830966032134312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (628098962512046508326690033546161104739277781054450556339827471722870868905232519825717776785114892936571337963256337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56471224706401973387947090714222644848158249002064740733707287064522895796968055022992298241 : Int) * (86687564513918183681089 : Int) * (628098962512046508326690033546161104739277781054450556339827471722870868905232519825717776785114892936571337963256337890625 : Int) = (4895352934916191509154700850109717848336958457773408525086585865472408682503972085126160647195175686563617519664449 : Int) * 173149986024797323142217064531367549584923762286184370679208979109605964863330830966032134312890625 * 3627484916008567235292225 := rfl
  have hBridge15 : (q11EdgeS003G029082F02LogP4 * (q11EdgeS003G029082F02LogY ^ 2)) = N3.frac (4895352934916191509154700850109717848336958457773408525086585865472408682503972085126160647195175686563617519664449) (628098962512046508326690033546161104739277781054450556339827471722870868905232519825717776785114892936571337963256337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (628098962512046508326690033546161104739277781054450556339827471722870868905232519825717776785114892936571337963256337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (628098962512046508326690033546161104739277781054450556339827471722870868905232519825717776785114892936571337963256337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4895352934916191509154700850109717848336958457773408525086585865472408682503972085126160647195175686563617519664449 : Int) * 628098962512046508326690033546161104739277781054450556339827471722870868905232519825717776785114892936571337963256337890625 = (4895352934916191509154700850109717848336958457773408525086585865472408682503972085126160647195175686563617519664449 : Int) * 628098962512046508326690033546161104739277781054450556339827471722870868905232519825717776785114892936571337963256337890625 := rfl
  have hBridge19 : (q11EdgeS003G029082F02LogP4 * (q11EdgeS003G029082F02LogY ^ 2)) = q11EdgeS003G029082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F02LogY ^ 2) 4 q11EdgeS003G029082F02LogP4 q11EdgeS003G029082F02LogP5 q11EdgeS003G029082F02LogP4_exact hBridge19
theorem q11EdgeS003G029082F02LogP6_exact : (q11EdgeS003G029082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G029082F02LogP6 := by
  have hBridge1 : q11EdgeS003G029082F02LogP6 = N3.frac (424366223363946074876122148598686258575259974433950530987952051730275982498479147658190080606718861879367898049500024011084092626906904961) (2278419512273079248844179608984080398332941104094157903103539798997811464805656171673243443553879903797833474330468174274626642960760972011962890625) := rfl
  have hBridge2 : q11EdgeS003G029082F02LogP5 = N3.frac (4895352934916191509154700850109717848336958457773408525086585865472408682503972085126160647195175686563617519664449) (628098962512046508326690033546161104739277781054450556339827471722870868905232519825717776785114892936571337963256337890625) := rfl
  have hBridge3 : q11EdgeS003G029082F02LogY = N3.frac (-294427519967) (1904595735585) := rfl
  have hInt4 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-294427519967 : Int) * (-294427519967 : Int) * (3627484916008567235292225 : Int) = (86687564513918183681089 : Int) * 1904595735585 * 1904595735585 := rfl
  have hBridge8 : (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) = N3.frac (86687564513918183681089) (3627484916008567235292225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F02LogY ^ 2) = (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) := pow_two q11EdgeS003G029082F02LogY
  have hBridge10 : (q11EdgeS003G029082F02LogY ^ 2) = N3.frac (86687564513918183681089) (3627484916008567235292225) := hBridge9.trans hBridge8
  have hInt11 : (628098962512046508326690033546161104739277781054450556339827471722870868905232519825717776785114892936571337963256337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2278419512273079248844179608984080398332941104094157903103539798997811464805656171673243443553879903797833474330468174274626642960760972011962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4895352934916191509154700850109717848336958457773408525086585865472408682503972085126160647195175686563617519664449 : Int) * (86687564513918183681089 : Int) * (2278419512273079248844179608984080398332941104094157903103539798997811464805656171673243443553879903797833474330468174274626642960760972011962890625 : Int) = (424366223363946074876122148598686258575259974433950530987952051730275982498479147658190080606718861879367898049500024011084092626906904961 : Int) * 628098962512046508326690033546161104739277781054450556339827471722870868905232519825717776785114892936571337963256337890625 * 3627484916008567235292225 := rfl
  have hBridge15 : (q11EdgeS003G029082F02LogP5 * (q11EdgeS003G029082F02LogY ^ 2)) = N3.frac (424366223363946074876122148598686258575259974433950530987952051730275982498479147658190080606718861879367898049500024011084092626906904961) (2278419512273079248844179608984080398332941104094157903103539798997811464805656171673243443553879903797833474330468174274626642960760972011962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2278419512273079248844179608984080398332941104094157903103539798997811464805656171673243443553879903797833474330468174274626642960760972011962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2278419512273079248844179608984080398332941104094157903103539798997811464805656171673243443553879903797833474330468174274626642960760972011962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (424366223363946074876122148598686258575259974433950530987952051730275982498479147658190080606718861879367898049500024011084092626906904961 : Int) * 2278419512273079248844179608984080398332941104094157903103539798997811464805656171673243443553879903797833474330468174274626642960760972011962890625 = (424366223363946074876122148598686258575259974433950530987952051730275982498479147658190080606718861879367898049500024011084092626906904961 : Int) * 2278419512273079248844179608984080398332941104094157903103539798997811464805656171673243443553879903797833474330468174274626642960760972011962890625 := rfl
  have hBridge19 : (q11EdgeS003G029082F02LogP5 * (q11EdgeS003G029082F02LogY ^ 2)) = q11EdgeS003G029082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F02LogY ^ 2) 5 q11EdgeS003G029082F02LogP5 q11EdgeS003G029082F02LogP6 q11EdgeS003G029082F02LogP5_exact hBridge19
def q11EdgeS003G029082F02LogPositive : QI := ⟨((3467927042187 : Rat) / 1099511627776), ((3467927042319 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G029082F02LogPositive_exact : logPos q11EdgeS003G029082F02LogArgument q11EdgeS003G029082F02LogK = q11EdgeS003G029082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G029082F02LogArgument q11EdgeS003G029082F02LogK q11EdgeS003G029082F02LogDown q11EdgeS003G029082F02LogUp q11EdgeS003G029082F02LogY q11EdgeS003G029082F02LogH0 q11EdgeS003G029082F02LogP6 q11EdgeS003G029082F02LogPositive
    q11EdgeS003G029082F02LogDown_exact q11EdgeS003G029082F02LogUp_exact q11EdgeS003G029082F02LogY_exact q11EdgeS003G029082F02LogH0_exact q11EdgeS003G029082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F02LogDown = N3.frac (805084107809) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G029082F02LogUp = N3.frac (402542053905) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G029082F02LogY = N3.frac (-294427519967) (1904595735585) := rfl
  have hBridge7 : q11EdgeS003G029082F02LogH0 = N3.frac (257960293961364142272940960016628568971094236056323206238563709245716933984012965116023715363372679802660568449454461579212) (255892169912315244133095939592880450078965021911072448879188969961169613257687322891959094245787548974158693244289619140625) := rfl
  have hBridge8 : q11EdgeS003G029082F02LogP6 = N3.frac (424366223363946074876122148598686258575259974433950530987952051730275982498479147658190080606718861879367898049500024011084092626906904961) (2278419512273079248844179608984080398332941104094157903103539798997811464805656171673243443553879903797833474330468174274626642960760972011962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (805084107809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805084107808 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G029082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1904595735585 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1904595735584 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-294427519967 : Int) * 1 < (0 : Int) * 1904595735585 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294427519966 rfl
  have hBridge16 : q11EdgeS003G029082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G029082F02LogY) = N3.frac (294427519967) (1904595735585) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-294427519967) (1904595735585))
  have hInt18 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (255892169912315244133095939592880450078965021911072448879188969961169613257687322891959094245787548974158693244289619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (487371135584587857350082716712278866247112257242204673229286225041412308449474954899340240586786077626071988516130157267918167431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-294427519967 : Int) * (257960293961364142272940960016628568971094236056323206238563709245716933984012965116023715363372679802660568449454461579212 : Int) * (487371135584587857350082716712278866247112257242204673229286225041412308449474954899340240586786077626071988516130157267918167431640625 : Int) = (-75950609601002730525624153269108056642759484832311712141410175469344905089807998145484946926794934343060142136875323716870675482126004 : Int) * 1904595735585 * 255892169912315244133095939592880450078965021911072448879188969961169613257687322891959094245787548974158693244289619140625 := rfl
  have hBridge22 : (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogH0) = N3.frac (-75950609601002730525624153269108056642759484832311712141410175469344905089807998145484946926794934343060142136875323716870675482126004) (487371135584587857350082716712278866247112257242204673229286225041412308449474954899340240586786077626071988516130157267918167431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (487371135584587857350082716712278866247112257242204673229286225041412308449474954899340240586786077626071988516130157267918167431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (487371135584587857350082716712278866247112257242204673229286225041412308449474954899340240586786077626071988516130157267918167431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-75950609601002730525624153269108056642759484832311712141410175469344905089807998145484946926794934343060142136875323716870675482126004 : Int) * (487371135584587857350082716712278866247112257242204673229286225041412308449474954899340240586786077626071988516130157267918167431640625 : Int) = (-151901219202005461051248306538216113285518969664623424282820350938689810179615996290969893853589868686120284273750647433741350964252008 : Int) * 1 * 487371135584587857350082716712278866247112257242204673229286225041412308449474954899340240586786077626071988516130157267918167431640625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogH0)) = N3.frac (-151901219202005461051248306538216113285518969664623424282820350938689810179615996290969893853589868686120284273750647433741350964252008) (487371135584587857350082716712278866247112257242204673229286225041412308449474954899340240586786077626071988516130157267918167431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2278419512273079248844179608984080398332941104094157903103539798997811464805656171673243443553879903797833474330468174274626642960760972011962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4339468086948962307345379523418892280817707769888694726562627537889559772616675055356596136638280321954583681171774247760014504851089705780484059089644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (294427519967 : Int) * (424366223363946074876122148598686258575259974433950530987952051730275982498479147658190080606718861879367898049500024011084092626906904961 : Int) * (4339468086948962307345379523418892280817707769888694726562627537889559772616675055356596136638280321954583681171774247760014504851089705780484059089644775390625 : Int) = (124945094702808614868500730958070639466635881094867879485145504947254448735491511794264901248916057180343106948307988673890441111224710241854998856287 : Int) * 1904595735585 * 2278419512273079248844179608984080398332941104094157903103539798997811464805656171673243443553879903797833474330468174274626642960760972011962890625 := rfl
  have hBridge32 : ((-q11EdgeS003G029082F02LogY) * q11EdgeS003G029082F02LogP6) = N3.frac (124945094702808614868500730958070639466635881094867879485145504947254448735491511794264901248916057180343106948307988673890441111224710241854998856287) (4339468086948962307345379523418892280817707769888694726562627537889559772616675055356596136638280321954583681171774247760014504851089705780484059089644775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1904595735585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-294427519967 : Int) * (-294427519967 : Int) * (3627484916008567235292225 : Int) = (86687564513918183681089 : Int) * 1904595735585 * 1904595735585 := rfl
  have hBridge37 : (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) = N3.frac (86687564513918183681089) (3627484916008567235292225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G029082F02LogY ^ 2) = (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogY) := pow_two q11EdgeS003G029082F02LogY
  have hBridge39 : (q11EdgeS003G029082F02LogY ^ 2) = N3.frac (86687564513918183681089) (3627484916008567235292225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3627484916008567235292225 - (86687564513918183681089 : Int) * 1) * (3627484916008567235292225 : Int) = (3540797351494649051611136 : Int) * 1 * 3627484916008567235292225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G029082F02LogY ^ 2)) = N3.frac (3540797351494649051611136) (3627484916008567235292225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4339468086948962307345379523418892280817707769888694726562627537889559772616675055356596136638280321954583681171774247760014504851089705780484059089644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3627484916008567235292225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4235765954906081925159130284087317516583846032225440159629210564013700424473210030003536675496944487041702394356336139849614555110054581938941434265600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3540797351494649051611136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (124945094702808614868500730958070639466635881094867879485145504947254448735491511794264901248916057180343106948307988673890441111224710241854998856287 : Int) * 3627484916008567235292225 * (4235765954906081925159130284087317516583846032225440159629210564013700424473210030003536675496944487041702394356336139849614555110054581938941434265600000000000 : Int) = (124945094702808614868500730958070639466635881094867879485145504947254448735491511794264901248916057180343106948307988673890441111224710241854998856287 : Int) * 4339468086948962307345379523418892280817707769888694726562627537889559772616675055356596136638280321954583681171774247760014504851089705780484059089644775390625 * (3540797351494649051611136 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G029082F02LogY) * q11EdgeS003G029082F02LogP6) / ((1 : Rat) - (q11EdgeS003G029082F02LogY ^ 2))) = N3.frac (124945094702808614868500730958070639466635881094867879485145504947254448735491511794264901248916057180343106948307988673890441111224710241854998856287) (4235765954906081925159130284087317516583846032225440159629210564013700424473210030003536675496944487041702394356336139849614555110054581938941434265600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4235765954906081925159130284087317516583846032225440159629210564013700424473210030003536675496944487041702394356336139849614555110054581938941434265600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2117882977453040962579565142043658758291923016112720079814605282006850212236605015001768337748472243520851197178168069924807277555027290969470717132800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (124945094702808614868500730958070639466635881094867879485145504947254448735491511794264901248916057180343106948307988673890441111224710241854998856287 : Int) * (2117882977453040962579565142043658758291923016112720079814605282006850212236605015001768337748472243520851197178168069924807277555027290969470717132800000000000 : Int) = (124945094702808614868500730958070639466635881094867879485145504947254448735491511794264901248916057180343106948307988673890441111224710241854998856287 : Int) * 1 * 4235765954906081925159130284087317516583846032225440159629210564013700424473210030003536675496944487041702394356336139849614555110054581938941434265600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G029082F02LogY) * q11EdgeS003G029082F02LogP6) / ((1 : Rat) - (q11EdgeS003G029082F02LogY ^ 2)))) = N3.frac (124945094702808614868500730958070639466635881094867879485145504947254448735491511794264901248916057180343106948307988673890441111224710241854998856287) (2117882977453040962579565142043658758291923016112720079814605282006850212236605015001768337748472243520851197178168069924807277555027290969470717132800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G029082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G029082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G029082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G029082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((402542053905 : Int) * 1099511627776 - (805084107809 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G029082F02LogUp - q11EdgeS003G029082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (805084107809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (805084107809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (805084107809 : Int) = (1 : Int) * 1099511627776 * (805084107809 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G029082F02LogUp - q11EdgeS003G029082F02LogDown) / q11EdgeS003G029082F02LogDown) = N3.frac (1) (805084107809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (487371135584587857350082716712278866247112257242204673229286225041412308449474954899340240586786077626071988516130157267918167431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2117882977453040962579565142043658758291923016112720079814605282006850212236605015001768337748472243520851197178168069924807277555027290969470717132800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4659342550396690117675043312496049268242230635447984175592131620415070466920531033003890343046638935745872633791969753834576010621060040132835577692160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-151901219202005461051248306538216113285518969664623424282820350938689810179615996290969893853589868686120284273750647433741350964252008 : Int) * 2117882977453040962579565142043658758291923016112720079814605282006850212236605015001768337748472243520851197178168069924807277555027290969470717132800000000000 - (124945094702808614868500730958070639466635881094867879485145504947254448735491511794264901248916057180343106948307988673890441111224710241854998856287 : Int) * 487371135584587857350082716712278866247112257242204673229286225041412308449474954899340240586786077626071988516130157267918167431640625) * (4659342550396690117675043312496049268242230635447984175592131620415070466920531033003890343046638935745872633791969753834576010621060040132835577692160000000000 : Int) = (-1452198873800905682211709547782777378338989115820368653103338895656181074467690146457627479914676157043620493016246700098177476205576220447116335483401510018769 : Int) * 487371135584587857350082716712278866247112257242204673229286225041412308449474954899340240586786077626071988516130157267918167431640625 * 2117882977453040962579565142043658758291923016112720079814605282006850212236605015001768337748472243520851197178168069924807277555027290969470717132800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082F02LogY) * q11EdgeS003G029082F02LogP6) / ((1 : Rat) - (q11EdgeS003G029082F02LogY ^ 2))))) = N3.frac (-1452198873800905682211709547782777378338989115820368653103338895656181074467690146457627479914676157043620493016246700098177476205576220447116335483401510018769) (4659342550396690117675043312496049268242230635447984175592131620415070466920531033003890343046638935745872633791969753834576010621060040132835577692160000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G029082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4659342550396690117675043312496049268242230635447984175592131620415070466920531033003890343046638935745872633791969753834576010621060040132835577692160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (45501392093717676930420344848594231135178033549296720464766910355615922528520810869178616631314833356893287439374704627290781353721289454422222438400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1452198873800905682211709547782777378338989115820368653103338895656181074467690146457627479914676157043620493016246700098177476205576220447116335483401510018769 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 4659342550396690117675043312496049268242230635447984175592131620415070466920531033003890343046638935745872633791969753834576010621060040132835577692160000000000) * (45501392093717676930420344848594231135178033549296720464766910355615922528520810869178616631314833356893287439374704627290781353721289454422222438400000000000000000000 : Int) = (143514178579603003223615775532820219923332267031361171984757866765583794342657107759144699060272908812681505248385226323506459318228982316384447338526677999876400096439 : Int) * 4659342550396690117675043312496049268242230635447984175592131620415070466920531033003890343046638935745872633791969753834576010621060040132835577692160000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082F02LogY) * q11EdgeS003G029082F02LogP6) / ((1 : Rat) - (q11EdgeS003G029082F02LogY ^ 2))))) + ((q11EdgeS003G029082F02LogK : Rat) * L2.lo)) = N3.frac (143514178579603003223615775532820219923332267031361171984757866765583794342657107759144699060272908812681505248385226323506459318228982316384447338526677999876400096439) (45501392093717676930420344848594231135178033549296720464766910355615922528520810869178616631314833356893287439374704627290781353721289454422222438400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (487371135584587857350082716712278866247112257242204673229286225041412308449474954899340240586786077626071988516130157267918167431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2117882977453040962579565142043658758291923016112720079814605282006850212236605015001768337748472243520851197178168069924807277555027290969470717132800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (23296712751983450588375216562480246341211153177239920877960658102075352334602655165019451715233194678729363168959848769172880053105300200664177888460800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-151901219202005461051248306538216113285518969664623424282820350938689810179615996290969893853589868686120284273750647433741350964252008 : Int) * 2117882977453040962579565142043658758291923016112720079814605282006850212236605015001768337748472243520851197178168069924807277555027290969470717132800000000000 + (124945094702808614868500730958070639466635881094867879485145504947254448735491511794264901248916057180343106948307988673890441111224710241854998856287 : Int) * 487371135584587857350082716712278866247112257242204673229286225041412308449474954899340240586786077626071988516130157267918167431640625) * (23296712751983450588375216562480246341211153177239920877960658102075352334602655165019451715233194678729363168959848769172880053105300200664177888460800000000000 : Int) = (-7260994366255736327596758211806870810617391510835853881429601129607704263498852860107324140099552957741949207113685147628111630202291397788638052096197575255531 : Int) * 487371135584587857350082716712278866247112257242204673229286225041412308449474954899340240586786077626071988516130157267918167431640625 * 2117882977453040962579565142043658758291923016112720079814605282006850212236605015001768337748472243520851197178168069924807277555027290969470717132800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082F02LogY) * q11EdgeS003G029082F02LogP6) / ((1 : Rat) - (q11EdgeS003G029082F02LogY ^ 2))))) = N3.frac (-7260994366255736327596758211806870810617391510835853881429601129607704263498852860107324140099552957741949207113685147628111630202291397788638052096197575255531) (23296712751983450588375216562480246341211153177239920877960658102075352334602655165019451715233194678729363168959848769172880053105300200664177888460800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (23296712751983450588375216562480246341211153177239920877960658102075352334602655165019451715233194678729363168959848769172880053105300200664177888460800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (805084107809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (23296712751983450588375216562480246341211153177239920877960658102075352334602655165019451715233194678729363168959848769172880053105300200664177888460800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7260994366255736327596758211806870810617391510835853881429601129607704263498852860107324140099552957741949207113685147628111630202291397788638052096197575255531 : Int) * 805084107809 + (1 : Int) * 23296712751983450588375216562480246341211153177239920877960658102075352334602655165019451715233194678729363168959848769172880053105300200664177888460800000000000) * (23296712751983450588375216562480246341211153177239920877960658102075352334602655165019451715233194678729363168959848769172880053105300200664177888460800000000000 : Int) = (-7260994366226799335143405231018724839795401162011068347589733111940442783439278395092568963758601397937523229546910565506793948007595092402999643084997575255531 : Int) * 23296712751983450588375216562480246341211153177239920877960658102075352334602655165019451715233194678729363168959848769172880053105300200664177888460800000000000 * 805084107809 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082F02LogY) * q11EdgeS003G029082F02LogP6) / ((1 : Rat) - (q11EdgeS003G029082F02LogY ^ 2))))) + ((q11EdgeS003G029082F02LogUp - q11EdgeS003G029082F02LogDown) / q11EdgeS003G029082F02LogDown)) = N3.frac (-7260994366226799335143405231018724839795401162011068347589733111940442783439278395092568963758601397937523229546910565506793948007595092402999643084997575255531) (23296712751983450588375216562480246341211153177239920877960658102075352334602655165019451715233194678729363168959848769172880053105300200664177888460800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G029082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (23296712751983450588375216562480246341211153177239920877960658102075352334602655165019451715233194678729363168959848769172880053105300200664177888460800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (45501392093717676930420344848594231135178033549296720464766910355615922528520810869178616631314833356893287439374704627290781353721289454422222438400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7260994366226799335143405231018724839795401162011068347589733111940442783439278395092568963758601397937523229546910565506793948007595092402999643084997575255531 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 23296712751983450588375216562480246341211153177239920877960658102075352334602655165019451715233194678729363168959848769172880053105300200664177888460800000000000) * (45501392093717676930420344848594231135178033549296720464766910355615922528520810869178616631314833356893287439374704627290781353721289454422222438400000000000000000000 : Int) = (143514178585028255325240045204021546690600666445234562902009853351963993938924638282007873274116253857809779650944774972681733241793601952475163031099991429254593239881 : Int) * 23296712751983450588375216562480246341211153177239920877960658102075352334602655165019451715233194678729363168959848769172880053105300200664177888460800000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082F02LogY) * q11EdgeS003G029082F02LogP6) / ((1 : Rat) - (q11EdgeS003G029082F02LogY ^ 2))))) + ((q11EdgeS003G029082F02LogUp - q11EdgeS003G029082F02LogDown) / q11EdgeS003G029082F02LogDown)) + ((q11EdgeS003G029082F02LogK : Rat) * L2.hi)) = N3.frac (143514178585028255325240045204021546690600666445234562902009853351963993938924638282007873274116253857809779650944774972681733241793601952475163031099991429254593239881) (45501392093717676930420344848594231135178033549296720464766910355615922528520810869178616631314833356893287439374704627290781353721289454422222438400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (45501392093717676930420344848594231135178033549296720464766910355615922528520810869178616631314833356893287439374704627290781353721289454422222438400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3467927042187 : Int) * 45501392093717676930420344848594231135178033549296720464766910355615922528520810869178616631314833356893287439374704627290781353721289454422222438400000000000000000000 ≤ (143514178579603003223615775532820219923332267031361171984757866765583794342657107759144699060272908812681505248385226323506459318228982316384447338526677999876400096439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37559204306484767089859394299985593488592194525747372706663393686822679447987236858267579276114850076408891561449437853468392941649920350123836465108596842688271089664 rfl
  have hInt115 : (143514178579603003223615775532820219923332267031361171984757866765583794342657107759144699060272908812681505248385226323506459318228982316384447338526677999876400096439 : Int) * 1099511627776 < ((3467927042187 : Int)+1) * 45501392093717676930420344848594231135178033549296720464766910355615922528520810869178616631314833356893287439374704627290781353721289454422222438400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7942187787232909840560950548608637646585839023549347758103516668793243080533574010911037355199983280484395877925266773822388412071369104298385973291403157311728910335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082F02LogY) * q11EdgeS003G029082F02LogP6) / ((1 : Rat) - (q11EdgeS003G029082F02LogY ^ 2))))) + ((q11EdgeS003G029082F02LogK : Rat) * L2.lo))) = N3.frac (3467927042187) 1099511627776 := root129_rdn_cert (3467927042187 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (45501392093717676930420344848594231135178033549296720464766910355615922528520810869178616631314833356893287439374704627290781353721289454422222438400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3467927042319 : Int)-1) * 45501392093717676930420344848594231135178033549296720464766910355615922528520810869178616631314833356893287439374704627290781353721289454422222438400000000000000000000 < (143514178585028255325240045204021546690600666445234562902009853351963993938924638282007873274116253857809779650944774972681733241793601952475163031099991429254593239881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42004609381534808934553322424299071414326164168382484182809026809027327380814076985034224207684847403631473029930523307597176004556570162923739988166559506323950534655 rfl
  have hInt119 : (143514178585028255325240045204021546690600666445234562902009853351963993938924638282007873274116253857809779650944774972681733241793601952475163031099991429254593239881 : Int) * 1099511627776 ≤ (3467927042319 : Int) * 45501392093717676930420344848594231135178033549296720464766910355615922528520810869178616631314833356893287439374704627290781353721289454422222438400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3496782712182867995867022424295159720851869380914236281957883546588595147706733884144392423629985953261814409444181319693605349164719291498482450233440493676049465344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082F02LogY) * q11EdgeS003G029082F02LogP6) / ((1 : Rat) - (q11EdgeS003G029082F02LogY ^ 2))))) + ((q11EdgeS003G029082F02LogUp - q11EdgeS003G029082F02LogDown) / q11EdgeS003G029082F02LogDown)) + ((q11EdgeS003G029082F02LogK : Rat) * L2.hi))) = N3.frac (3467927042319) 1099511627776 := root129_rup_cert (3467927042319 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G029082F02LogPositive.lo = N3.frac (3467927042187) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G029082F02LogPositive.hi = N3.frac (3467927042319) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3467927042187 : Int) * 1099511627776 = (3467927042187 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082F02LogY) * q11EdgeS003G029082F02LogP6) / ((1 : Rat) - (q11EdgeS003G029082F02LogY ^ 2))))) + ((q11EdgeS003G029082F02LogK : Rat) * L2.lo))) = q11EdgeS003G029082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3467927042319 : Int) * 1099511627776 = (3467927042319 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G029082F02LogY * q11EdgeS003G029082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082F02LogY) * q11EdgeS003G029082F02LogP6) / ((1 : Rat) - (q11EdgeS003G029082F02LogY ^ 2))))) + ((q11EdgeS003G029082F02LogUp - q11EdgeS003G029082F02LogDown) / q11EdgeS003G029082F02LogDown)) + ((q11EdgeS003G029082F02LogK : Rat) * L2.hi))) = q11EdgeS003G029082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G029082F02LogValue : QI := ⟨((3467927042187 : Rat) / 1099511627776), ((3467927042319 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G029082F02LogValue_exact : logI q11EdgeS003G029082F02LogArgument = q11EdgeS003G029082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G029082F02LogArgument q11EdgeS003G029082F02LogK q11EdgeS003G029082F02LogPositive q11EdgeS003G029082F02LogValue q11EdgeS003G029082F02LogK_exact q11EdgeS003G029082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F02LogArgument = N3.frac (625672542087644998966597378070800915101594041) (26702731604872760189284668915924876025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26702731604872760189284668915924876025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26702731604872760189284668915924876024999999 rfl
  have hInt7 : (0 : Int) * 26702731604872760189284668915924876025000000 < (625672542087644998966597378070800915101594041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625672542087644998966597378070800915101594040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G029082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082F02LogPositive.lo = N3.frac (3467927042187) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G029082F02LogPositive.hi = N3.frac (3467927042319) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G029082F02LogValue.lo = N3.frac (3467927042187) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G029082F02LogValue.hi = N3.frac (3467927042319) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3467927042187 : Int) * 1099511627776 = (3467927042187 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G029082F02LogPositive.lo = q11EdgeS003G029082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3467927042319 : Int) * 1099511627776 = (3467927042319 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G029082F02LogPositive.hi = q11EdgeS003G029082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G029082F02AtanMagnitude : Rat := ((24925517687378944145429 : Rat) / 2095497579050000000000)
def q11EdgeS003G029082F02AtanReduced : Rat := ((2095497579050000000000 : Rat) / 24925517687378944145429)
def q11EdgeS003G029082F02AtanRatio : Rat := ((2095497579050000000000 : Rat) / 24925517687378944145429)
def q11EdgeS003G029082F02AtanDown : Rat := ((92436353099 : Rat) / 1099511627776)
def q11EdgeS003G029082F02AtanUp : Rat := ((23109088275 : Rat) / 274877906944)
def q11EdgeS003G029082F02AtanIndex : Nat := 0
theorem q11EdgeS003G029082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G029082F02AtanArgument = q11EdgeS003G029082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G029082F02AtanArgument = N3.frac (24925517687378944145429) (2095497579050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (0 : Int) * 2095497579050000000000 ≤ (24925517687378944145429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24925517687378944145429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G029082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G029082F02AtanMagnitude = N3.frac (24925517687378944145429) (2095497579050000000000) := rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24925517687378944145429 : Int) * 2095497579050000000000 = (24925517687378944145429 : Int) * 2095497579050000000000 := rfl
  have hBridge11 : q11EdgeS003G029082F02AtanArgument = q11EdgeS003G029082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G029082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G029082F02AtanMagnitude = q11EdgeS003G029082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G029082F02AtanMagnitude = N3.frac (24925517687378944145429) (2095497579050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (1 : Int) * 2095497579050000000000 < (24925517687378944145429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22830020108328944145428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G029082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24925517687378944145429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24925517687378944145429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2095497579050000000000 * (24925517687378944145429 : Int) = (2095497579050000000000 : Int) * 1 * (24925517687378944145429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G029082F02AtanMagnitude) = N3.frac (2095497579050000000000) (24925517687378944145429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G029082F02AtanReduced = N3.frac (2095497579050000000000) (24925517687378944145429) := rfl
  have hInt14 : (24925517687378944145429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24925517687378944145429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2095497579050000000000 : Int) * 24925517687378944145429 = (2095497579050000000000 : Int) * 24925517687378944145429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G029082F02AtanMagnitude) = q11EdgeS003G029082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G029082F02AtanIndex_exact : atIdx q11EdgeS003G029082F02AtanReduced = q11EdgeS003G029082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G029082F02AtanReduced = N3.frac (2095497579050000000000) (24925517687378944145429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24925517687378944145429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24925517687378944145428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2095497579050000000000 : Int) * 8 < (1 : Int) * 24925517687378944145429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8161537054978944145428 rfl
  have hBridge13 : q11EdgeS003G029082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G029082F02AtanIndex]
theorem q11EdgeS003G029082F02AtanRatio_exact : (q11EdgeS003G029082F02AtanReduced - (q11EdgeS003G029082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G029082F02AtanReduced * ((q11EdgeS003G029082F02AtanIndex : Rat) / 4)) = q11EdgeS003G029082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G029082F02AtanReduced = N3.frac (2095497579050000000000) (24925517687378944145429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G029082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G029082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G029082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G029082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24925517687378944145429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24925517687378944145429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2095497579050000000000 : Int) * 1 - (0 : Int) * 24925517687378944145429) * (24925517687378944145429 : Int) = (2095497579050000000000 : Int) * 24925517687378944145429 * 1 := rfl
  have hBridge16 : (q11EdgeS003G029082F02AtanReduced - ((q11EdgeS003G029082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2095497579050000000000) (24925517687378944145429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24925517687378944145429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2095497579050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24925517687378944145429 * 1 := rfl
  have hBridge22 : (q11EdgeS003G029082F02AtanReduced * ((q11EdgeS003G029082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G029082F02AtanReduced * ((q11EdgeS003G029082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24925517687378944145429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24925517687378944145429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2095497579050000000000 : Int) * 1 * (24925517687378944145429 : Int) = (2095497579050000000000 : Int) * 24925517687378944145429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082F02AtanReduced - ((q11EdgeS003G029082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082F02AtanReduced * ((q11EdgeS003G029082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2095497579050000000000) (24925517687378944145429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G029082F02AtanRatio = N3.frac (2095497579050000000000) (24925517687378944145429) := rfl
  have hInt35 : (24925517687378944145429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24925517687378944145429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2095497579050000000000 : Int) * 24925517687378944145429 = (2095497579050000000000 : Int) * 24925517687378944145429 := rfl
  have hBridge38 : ((q11EdgeS003G029082F02AtanReduced - ((q11EdgeS003G029082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082F02AtanReduced * ((q11EdgeS003G029082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G029082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G029082F02AtanDown_exact : rdn q11EdgeS003G029082F02AtanRatio = q11EdgeS003G029082F02AtanDown := by
  have hBridge1 : q11EdgeS003G029082F02AtanRatio = N3.frac (2095497579050000000000) (24925517687378944145429) := rfl
  have hInt2 : 0 < (24925517687378944145429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (92436353099 : Int) * 24925517687378944145429 ≤ (2095497579050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16002758848126149165529 rfl
  have hInt4 : (2095497579050000000000 : Int) * 1099511627776 < ((92436353099 : Int)+1) * 24925517687378944145429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8922758839252794979899 rfl
  have hBridge5 : (rdn q11EdgeS003G029082F02AtanRatio) = N3.frac (92436353099) 1099511627776 := root129_rdn_cert (92436353099 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082F02AtanDown = N3.frac (92436353099) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92436353099 : Int) * 1099511627776 = (92436353099 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G029082F02AtanRatio) = q11EdgeS003G029082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G029082F02AtanUp_exact : rup q11EdgeS003G029082F02AtanRatio = q11EdgeS003G029082F02AtanUp := by
  have hBridge1 : q11EdgeS003G029082F02AtanRatio = N3.frac (2095497579050000000000) (24925517687378944145429) := rfl
  have hInt2 : 0 < (24925517687378944145429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((92436353100 : Int)-1) * 24925517687378944145429 < (2095497579050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16002758848126149165528 rfl
  have hInt4 : (2095497579050000000000 : Int) * 1099511627776 ≤ (92436353100 : Int) * 24925517687378944145429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8922758839252794979900 rfl
  have hBridge5 : (rup q11EdgeS003G029082F02AtanRatio) = N3.frac (92436353100) 1099511627776 := root129_rup_cert (92436353100 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082F02AtanUp = N3.frac (23109088275) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92436353100 : Int) * 274877906944 = (23109088275 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G029082F02AtanRatio) = q11EdgeS003G029082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G029082F02AtanH0 : Rat := ((8926504985486088085364762298969386719121417957860396775545601134067266342077220023590652366976159786476371966754657200803453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G029082F02AtanH1 : Rat := ((2456655480768815014159836999962628907192778401037478957670044122037058129139493538921840950329053787 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G029082F02AtanH2 : Rat := ((1218277353587544770957379726810253356859623614369575484409234135580536238093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G029082F02AtanH3 : Rat := ((143897879194546430732889165385081051800198033080335 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G029082F02AtanH4 : Rat := ((13221283701392733859633727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G029082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082F02AtanP1 : Rat := ((8544479374243006903801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G029082F02AtanP2 : Rat := ((73008127776864166830593545756442948468247601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G029082F02AtanP3 : Rat := ((623816441941513826967065050475898061632053944023850019079256031401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G029082F02AtanP4 : Rat := ((5330186721482925110952255853325676808057971471499239953925655992006985607991311842255201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G029082F02AtanP5 : Rat := ((45543670502574808475586980400013276880694546144524644858000296169851424949352074383912642802418875716298919001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G029082F02AtanP6 : Rat := ((389146953236570091268216974376888678436319707200251767952866545325068468400824388216585304680188896797660667803838411751436298022801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G029082F02AtanH6_exact : hsum (-q11EdgeS003G029082F02AtanDown ^ 2) 6 0 = q11EdgeS003G029082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G029082F02AtanDown = N3.frac (92436353099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92436353099 : Int) * (92436353099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8544479374243006903801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F02AtanDown ^ 2) = (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) := pow_two q11EdgeS003G029082F02AtanDown
  have hBridge8 : (q11EdgeS003G029082F02AtanDown ^ 2) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F02AtanDown ^ 2)) = N3.frac (-8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G029082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G029082F02AtanH5_exact : hsum (-q11EdgeS003G029082F02AtanDown ^ 2) 5 1 = q11EdgeS003G029082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G029082F02AtanDown = N3.frac (92436353099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92436353099 : Int) * (92436353099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8544479374243006903801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F02AtanDown ^ 2) = (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) := pow_two q11EdgeS003G029082F02AtanDown
  have hBridge8 : (q11EdgeS003G029082F02AtanDown ^ 2) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F02AtanDown ^ 2)) = N3.frac (-8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8544479374243006903801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F02AtanDown ^ 2)) * q11EdgeS003G029082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082F02AtanDown ^ 2)) * q11EdgeS003G029082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082F02AtanDown ^ 2)) * q11EdgeS003G029082F02AtanH6)) = q11EdgeS003G029082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F02AtanDown ^ 2) 5 0 q11EdgeS003G029082F02AtanH6 q11EdgeS003G029082F02AtanH5 q11EdgeS003G029082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1b7b87005b57db53 : q11EdgeS003G029082F02AtanH4 = N3.frac (13221283701392733859633727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G029082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F02AtanH4_exact : hsum (-q11EdgeS003G029082F02AtanDown ^ 2) 4 2 = q11EdgeS003G029082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G029082F02AtanDown = N3.frac (92436353099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92436353099 : Int) * (92436353099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8544479374243006903801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F02AtanDown ^ 2) = (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) := pow_two q11EdgeS003G029082F02AtanDown
  have hBridge8 : (q11EdgeS003G029082F02AtanDown ^ 2) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F02AtanDown ^ 2)) = N3.frac (-8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F02AtanH4 = N3.frac (13221283701392733859633727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b7b87005b57db53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8544479374243006903801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8544479374243006903801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F02AtanDown ^ 2)) * q11EdgeS003G029082F02AtanH5) = N3.frac (-8544479374243006903801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8544479374243006903801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13221283701392733859633727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082F02AtanDown ^ 2)) * q11EdgeS003G029082F02AtanH5)) = N3.frac (13221283701392733859633727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13221283701392733859633727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13221283701392733859633727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082F02AtanDown ^ 2)) * q11EdgeS003G029082F02AtanH5)) = q11EdgeS003G029082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F02AtanDown ^ 2) 4 1 q11EdgeS003G029082F02AtanH5 q11EdgeS003G029082F02AtanH4 q11EdgeS003G029082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c4f93eb5247f8215 : q11EdgeS003G029082F02AtanH3 = N3.frac (143897879194546430732889165385081051800198033080335) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G029082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F02AtanH3_exact : hsum (-q11EdgeS003G029082F02AtanDown ^ 2) 3 3 = q11EdgeS003G029082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G029082F02AtanDown = N3.frac (92436353099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92436353099 : Int) * (92436353099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8544479374243006903801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F02AtanDown ^ 2) = (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) := pow_two q11EdgeS003G029082F02AtanDown
  have hBridge8 : (q11EdgeS003G029082F02AtanDown ^ 2) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F02AtanDown ^ 2)) = N3.frac (-8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F02AtanH3 = N3.frac (143897879194546430732889165385081051800198033080335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4f93eb5247f8215
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F02AtanH4 = N3.frac (13221283701392733859633727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b7b87005b57db53
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8544479374243006903801 : Int) * (13221283701392733859633727 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-112968985887565452753661864832995306534184096327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F02AtanDown ^ 2)) * q11EdgeS003G029082F02AtanH4) = N3.frac (-112968985887565452753661864832995306534184096327) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-112968985887565452753661864832995306534184096327 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143897879194546430732889165385081051800198033080335 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082F02AtanDown ^ 2)) * q11EdgeS003G029082F02AtanH4)) = N3.frac (143897879194546430732889165385081051800198033080335) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143897879194546430732889165385081051800198033080335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143897879194546430732889165385081051800198033080335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082F02AtanDown ^ 2)) * q11EdgeS003G029082F02AtanH4)) = q11EdgeS003G029082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F02AtanDown ^ 2) 3 2 q11EdgeS003G029082F02AtanH4 q11EdgeS003G029082F02AtanH3 q11EdgeS003G029082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3ffe216244011d08 : q11EdgeS003G029082F02AtanH2 = N3.frac (1218277353587544770957379726810253356859623614369575484409234135580536238093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G029082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F02AtanH2_exact : hsum (-q11EdgeS003G029082F02AtanDown ^ 2) 2 4 = q11EdgeS003G029082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G029082F02AtanDown = N3.frac (92436353099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92436353099 : Int) * (92436353099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8544479374243006903801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F02AtanDown ^ 2) = (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) := pow_two q11EdgeS003G029082F02AtanDown
  have hBridge8 : (q11EdgeS003G029082F02AtanDown ^ 2) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F02AtanDown ^ 2)) = N3.frac (-8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F02AtanH2 = N3.frac (1218277353587544770957379726810253356859623614369575484409234135580536238093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ffe216244011d08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F02AtanH3 = N3.frac (143897879194546430732889165385081051800198033080335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4f93eb5247f8215
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8544479374243006903801 : Int) * (143897879194546430732889165385081051800198033080335 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1229532460775113888769088240917834921764545233045690713807792383049853335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F02AtanDown ^ 2)) * q11EdgeS003G029082F02AtanH3) = N3.frac (-1229532460775113888769088240917834921764545233045690713807792383049853335) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1229532460775113888769088240917834921764545233045690713807792383049853335 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218277353587544770957379726810253356859623614369575484409234135580536238093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082F02AtanDown ^ 2)) * q11EdgeS003G029082F02AtanH3)) = N3.frac (1218277353587544770957379726810253356859623614369575484409234135580536238093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218277353587544770957379726810253356859623614369575484409234135580536238093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218277353587544770957379726810253356859623614369575484409234135580536238093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082F02AtanDown ^ 2)) * q11EdgeS003G029082F02AtanH3)) = q11EdgeS003G029082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F02AtanDown ^ 2) 2 3 q11EdgeS003G029082F02AtanH3 q11EdgeS003G029082F02AtanH2 q11EdgeS003G029082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a5ff38407fc5ba56 : q11EdgeS003G029082F02AtanH1 = N3.frac (2456655480768815014159836999962628907192778401037478957670044122037058129139493538921840950329053787) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G029082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F02AtanH1_exact : hsum (-q11EdgeS003G029082F02AtanDown ^ 2) 1 5 = q11EdgeS003G029082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G029082F02AtanDown = N3.frac (92436353099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92436353099 : Int) * (92436353099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8544479374243006903801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F02AtanDown ^ 2) = (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) := pow_two q11EdgeS003G029082F02AtanDown
  have hBridge8 : (q11EdgeS003G029082F02AtanDown ^ 2) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F02AtanDown ^ 2)) = N3.frac (-8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F02AtanH1 = N3.frac (2456655480768815014159836999962628907192778401037478957670044122037058129139493538921840950329053787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a5ff38407fc5ba56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F02AtanH2 = N3.frac (1218277353587544770957379726810253356859623614369575484409234135580536238093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ffe216244011d08
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8544479374243006903801 : Int) * (1218277353587544770957379726810253356859623614369575484409234135580536238093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10409545719836131006413070663203785173345322284454991618788934997605654137146296354680260082691493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F02AtanDown ^ 2)) * q11EdgeS003G029082F02AtanH2) = N3.frac (-10409545719836131006413070663203785173345322284454991618788934997605654137146296354680260082691493) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10409545719836131006413070663203785173345322284454991618788934997605654137146296354680260082691493 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456655480768815014159836999962628907192778401037478957670044122037058129139493538921840950329053787 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082F02AtanDown ^ 2)) * q11EdgeS003G029082F02AtanH2)) = N3.frac (2456655480768815014159836999962628907192778401037478957670044122037058129139493538921840950329053787) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456655480768815014159836999962628907192778401037478957670044122037058129139493538921840950329053787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456655480768815014159836999962628907192778401037478957670044122037058129139493538921840950329053787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082F02AtanDown ^ 2)) * q11EdgeS003G029082F02AtanH2)) = q11EdgeS003G029082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F02AtanDown ^ 2) 1 4 q11EdgeS003G029082F02AtanH2 q11EdgeS003G029082F02AtanH1 q11EdgeS003G029082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1dcc8d2b6947f13a : q11EdgeS003G029082F02AtanH0 = N3.frac (8926504985486088085364762298969386719121417957860396775545601134067266342077220023590652366976159786476371966754657200803453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G029082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F02AtanH0_exact : hsum (-q11EdgeS003G029082F02AtanDown ^ 2) 0 6 = q11EdgeS003G029082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G029082F02AtanDown = N3.frac (92436353099) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92436353099 : Int) * (92436353099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8544479374243006903801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F02AtanDown ^ 2) = (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) := pow_two q11EdgeS003G029082F02AtanDown
  have hBridge8 : (q11EdgeS003G029082F02AtanDown ^ 2) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F02AtanDown ^ 2)) = N3.frac (-8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F02AtanH0 = N3.frac (8926504985486088085364762298969386719121417957860396775545601134067266342077220023590652366976159786476371966754657200803453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1dcc8d2b6947f13a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F02AtanH1 = N3.frac (2456655480768815014159836999962628907192778401037478957670044122037058129139493538921840950329053787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a5ff38407fc5ba56
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8544479374243006903801 : Int) * (2456655480768815014159836999962628907192778401037478957670044122037058129139493538921840950329053787 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-20990842085050177792997632021049425431012614292862696412633536346077668211134715801068782139517799449032524130912863744387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F02AtanDown ^ 2)) * q11EdgeS003G029082F02AtanH1) = N3.frac (-20990842085050177792997632021049425431012614292862696412633536346077668211134715801068782139517799449032524130912863744387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-20990842085050177792997632021049425431012614292862696412633536346077668211134715801068782139517799449032524130912863744387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8926504985486088085364762298969386719121417957860396775545601134067266342077220023590652366976159786476371966754657200803453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082F02AtanDown ^ 2)) * q11EdgeS003G029082F02AtanH1)) = N3.frac (8926504985486088085364762298969386719121417957860396775545601134067266342077220023590652366976159786476371966754657200803453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8926504985486088085364762298969386719121417957860396775545601134067266342077220023590652366976159786476371966754657200803453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8926504985486088085364762298969386719121417957860396775545601134067266342077220023590652366976159786476371966754657200803453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082F02AtanDown ^ 2)) * q11EdgeS003G029082F02AtanH1)) = q11EdgeS003G029082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F02AtanDown ^ 2) 0 5 q11EdgeS003G029082F02AtanH1 q11EdgeS003G029082F02AtanH0 q11EdgeS003G029082F02AtanH1_exact hBridge33
theorem q11EdgeS003G029082F02AtanP0_exact : (q11EdgeS003G029082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G029082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G029082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_17d1e4b6de560f28 : q11EdgeS003G029082F02AtanP1 = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G029082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F02AtanP1_exact : (q11EdgeS003G029082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G029082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G029082F02AtanP1 = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17d1e4b6de560f28
  have hBridge2 : q11EdgeS003G029082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082F02AtanDown = N3.frac (92436353099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92436353099 : Int) * (92436353099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8544479374243006903801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F02AtanDown ^ 2) = (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) := pow_two q11EdgeS003G029082F02AtanDown
  have hBridge10 : (q11EdgeS003G029082F02AtanDown ^ 2) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8544479374243006903801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8544479374243006903801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F02AtanP0 * (q11EdgeS003G029082F02AtanDown ^ 2)) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8544479374243006903801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8544479374243006903801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F02AtanP0 * (q11EdgeS003G029082F02AtanDown ^ 2)) = q11EdgeS003G029082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F02AtanDown ^ 2) 0 q11EdgeS003G029082F02AtanP0 q11EdgeS003G029082F02AtanP1 q11EdgeS003G029082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_07845076a149f4df : q11EdgeS003G029082F02AtanP2 = N3.frac (73008127776864166830593545756442948468247601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G029082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F02AtanP2_exact : (q11EdgeS003G029082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G029082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G029082F02AtanP2 = N3.frac (73008127776864166830593545756442948468247601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07845076a149f4df
  have hBridge2 : q11EdgeS003G029082F02AtanP1 = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17d1e4b6de560f28
  have hBridge3 : q11EdgeS003G029082F02AtanDown = N3.frac (92436353099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92436353099 : Int) * (92436353099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8544479374243006903801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F02AtanDown ^ 2) = (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) := pow_two q11EdgeS003G029082F02AtanDown
  have hBridge10 : (q11EdgeS003G029082F02AtanDown ^ 2) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8544479374243006903801 : Int) * (8544479374243006903801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (73008127776864166830593545756442948468247601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F02AtanP1 * (q11EdgeS003G029082F02AtanDown ^ 2)) = N3.frac (73008127776864166830593545756442948468247601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73008127776864166830593545756442948468247601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (73008127776864166830593545756442948468247601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F02AtanP1 * (q11EdgeS003G029082F02AtanDown ^ 2)) = q11EdgeS003G029082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F02AtanDown ^ 2) 1 q11EdgeS003G029082F02AtanP1 q11EdgeS003G029082F02AtanP2 q11EdgeS003G029082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1cef26a3ae6f9f52 : q11EdgeS003G029082F02AtanP3 = N3.frac (623816441941513826967065050475898061632053944023850019079256031401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G029082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F02AtanP3_exact : (q11EdgeS003G029082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G029082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G029082F02AtanP3 = N3.frac (623816441941513826967065050475898061632053944023850019079256031401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1cef26a3ae6f9f52
  have hBridge2 : q11EdgeS003G029082F02AtanP2 = N3.frac (73008127776864166830593545756442948468247601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07845076a149f4df
  have hBridge3 : q11EdgeS003G029082F02AtanDown = N3.frac (92436353099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92436353099 : Int) * (92436353099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8544479374243006903801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F02AtanDown ^ 2) = (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) := pow_two q11EdgeS003G029082F02AtanDown
  have hBridge10 : (q11EdgeS003G029082F02AtanDown ^ 2) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73008127776864166830593545756442948468247601 : Int) * (8544479374243006903801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (623816441941513826967065050475898061632053944023850019079256031401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F02AtanP2 * (q11EdgeS003G029082F02AtanDown ^ 2)) = N3.frac (623816441941513826967065050475898061632053944023850019079256031401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (623816441941513826967065050475898061632053944023850019079256031401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (623816441941513826967065050475898061632053944023850019079256031401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F02AtanP2 * (q11EdgeS003G029082F02AtanDown ^ 2)) = q11EdgeS003G029082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F02AtanDown ^ 2) 2 q11EdgeS003G029082F02AtanP2 q11EdgeS003G029082F02AtanP3 q11EdgeS003G029082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_38a2d4bc73525970 : q11EdgeS003G029082F02AtanP4 = N3.frac (5330186721482925110952255853325676808057971471499239953925655992006985607991311842255201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G029082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F02AtanP4_exact : (q11EdgeS003G029082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G029082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G029082F02AtanP4 = N3.frac (5330186721482925110952255853325676808057971471499239953925655992006985607991311842255201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_38a2d4bc73525970
  have hBridge2 : q11EdgeS003G029082F02AtanP3 = N3.frac (623816441941513826967065050475898061632053944023850019079256031401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1cef26a3ae6f9f52
  have hBridge3 : q11EdgeS003G029082F02AtanDown = N3.frac (92436353099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92436353099 : Int) * (92436353099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8544479374243006903801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F02AtanDown ^ 2) = (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) := pow_two q11EdgeS003G029082F02AtanDown
  have hBridge10 : (q11EdgeS003G029082F02AtanDown ^ 2) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (623816441941513826967065050475898061632053944023850019079256031401 : Int) * (8544479374243006903801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5330186721482925110952255853325676808057971471499239953925655992006985607991311842255201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F02AtanP3 * (q11EdgeS003G029082F02AtanDown ^ 2)) = N3.frac (5330186721482925110952255853325676808057971471499239953925655992006985607991311842255201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5330186721482925110952255853325676808057971471499239953925655992006985607991311842255201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5330186721482925110952255853325676808057971471499239953925655992006985607991311842255201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F02AtanP3 * (q11EdgeS003G029082F02AtanDown ^ 2)) = q11EdgeS003G029082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F02AtanDown ^ 2) 3 q11EdgeS003G029082F02AtanP3 q11EdgeS003G029082F02AtanP4 q11EdgeS003G029082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_839c9a8a3d62ac8e : q11EdgeS003G029082F02AtanP5 = N3.frac (45543670502574808475586980400013276880694546144524644858000296169851424949352074383912642802418875716298919001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G029082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F02AtanP5_exact : (q11EdgeS003G029082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G029082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G029082F02AtanP5 = N3.frac (45543670502574808475586980400013276880694546144524644858000296169851424949352074383912642802418875716298919001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_839c9a8a3d62ac8e
  have hBridge2 : q11EdgeS003G029082F02AtanP4 = N3.frac (5330186721482925110952255853325676808057971471499239953925655992006985607991311842255201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_38a2d4bc73525970
  have hBridge3 : q11EdgeS003G029082F02AtanDown = N3.frac (92436353099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92436353099 : Int) * (92436353099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8544479374243006903801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F02AtanDown ^ 2) = (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) := pow_two q11EdgeS003G029082F02AtanDown
  have hBridge10 : (q11EdgeS003G029082F02AtanDown ^ 2) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5330186721482925110952255853325676808057971471499239953925655992006985607991311842255201 : Int) * (8544479374243006903801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (45543670502574808475586980400013276880694546144524644858000296169851424949352074383912642802418875716298919001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F02AtanP4 * (q11EdgeS003G029082F02AtanDown ^ 2)) = N3.frac (45543670502574808475586980400013276880694546144524644858000296169851424949352074383912642802418875716298919001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45543670502574808475586980400013276880694546144524644858000296169851424949352074383912642802418875716298919001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (45543670502574808475586980400013276880694546144524644858000296169851424949352074383912642802418875716298919001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F02AtanP4 * (q11EdgeS003G029082F02AtanDown ^ 2)) = q11EdgeS003G029082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F02AtanDown ^ 2) 4 q11EdgeS003G029082F02AtanP4 q11EdgeS003G029082F02AtanP5 q11EdgeS003G029082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e1258c11c3ab14af : q11EdgeS003G029082F02AtanP6 = N3.frac (389146953236570091268216974376888678436319707200251767952866545325068468400824388216585304680188896797660667803838411751436298022801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G029082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F02AtanP6_exact : (q11EdgeS003G029082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G029082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G029082F02AtanP6 = N3.frac (389146953236570091268216974376888678436319707200251767952866545325068468400824388216585304680188896797660667803838411751436298022801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e1258c11c3ab14af
  have hBridge2 : q11EdgeS003G029082F02AtanP5 = N3.frac (45543670502574808475586980400013276880694546144524644858000296169851424949352074383912642802418875716298919001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_839c9a8a3d62ac8e
  have hBridge3 : q11EdgeS003G029082F02AtanDown = N3.frac (92436353099) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92436353099 : Int) * (92436353099 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8544479374243006903801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F02AtanDown ^ 2) = (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanDown) := pow_two q11EdgeS003G029082F02AtanDown
  have hBridge10 : (q11EdgeS003G029082F02AtanDown ^ 2) = N3.frac (8544479374243006903801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45543670502574808475586980400013276880694546144524644858000296169851424949352074383912642802418875716298919001 : Int) * (8544479374243006903801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (389146953236570091268216974376888678436319707200251767952866545325068468400824388216585304680188896797660667803838411751436298022801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F02AtanP5 * (q11EdgeS003G029082F02AtanDown ^ 2)) = N3.frac (389146953236570091268216974376888678436319707200251767952866545325068468400824388216585304680188896797660667803838411751436298022801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (389146953236570091268216974376888678436319707200251767952866545325068468400824388216585304680188896797660667803838411751436298022801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (389146953236570091268216974376888678436319707200251767952866545325068468400824388216585304680188896797660667803838411751436298022801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F02AtanP5 * (q11EdgeS003G029082F02AtanDown ^ 2)) = q11EdgeS003G029082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F02AtanDown ^ 2) 5 q11EdgeS003G029082F02AtanP5 q11EdgeS003G029082F02AtanP6 q11EdgeS003G029082F02AtanP5_exact hBridge19
def q11EdgeS003G029082F02AtanSeries : QI := ⟨((12967828555618051205939086765056472078384432104641109885372080423786699527980459509866165034611431642156116099291876061400965340859989995748637857083465626617901 : Rat) / (45045 * 2 ^ 520)), ((12967828555758919650671545690261540517317915638179033227659814895599460891204488523595903823577943151582003599129041911788023959444008081971595974224595308967891 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G029082F02AtanShifted : QI := ⟨((12967828555618051205939086765056472078384432104641109885372080423786699527980459509866165034611431642156116099291876061400965340859989995748637857083465626617901 : Rat) / (45045 * 2 ^ 520)), ((12967828555758919650671545690261540517317915638179033227659814895599460891204488523595903823577943151582003599129041911788023959444008081971595974224595308967891 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G029082F02AtanPositive : QI := ⟨((4384932895028362667803989597874914932373322559067455387038756895334838889302430890603281251498711159575327545086788294819926855828381201453483514286763880304986904753313968057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4384932895031049520173403373351495108258749706690030703200246167539240846693015131135722786889696267981309357513758851106918726698029013807545852486660650265415781492070780999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G029082F02AtanValue : QI := ⟨((1634889328937 : Rat) / 1099511627776), ((1634889328939 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b55b4563b1740d69 : q11EdgeS003G029082F02AtanSeries.lo = N3.frac (12967828555618051205939086765056472078384432104641109885372080423786699527980459509866165034611431642156116099291876061400965340859989995748637857083465626617901) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8551d80aaa84d27f : q11EdgeS003G029082F02AtanSeries.hi = N3.frac (12967828555758919650671545690261540517317915638179033227659814895599460891204488523595903823577943151582003599129041911788023959444008081971595974224595308967891) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F02AtanSeries_exact : atser q11EdgeS003G029082F02AtanRatio = q11EdgeS003G029082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G029082F02AtanRatio q11EdgeS003G029082F02AtanDown q11EdgeS003G029082F02AtanUp q11EdgeS003G029082F02AtanH0 q11EdgeS003G029082F02AtanP6 q11EdgeS003G029082F02AtanSeries
    q11EdgeS003G029082F02AtanDown_exact q11EdgeS003G029082F02AtanUp_exact q11EdgeS003G029082F02AtanH0_exact q11EdgeS003G029082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F02AtanDown = N3.frac (92436353099) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G029082F02AtanUp = N3.frac (23109088275) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G029082F02AtanH0 = N3.frac (8926504985486088085364762298969386719121417957860396775545601134067266342077220023590652366976159786476371966754657200803453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1dcc8d2b6947f13a
  have hBridge7 : q11EdgeS003G029082F02AtanP6 = N3.frac (389146953236570091268216974376888678436319707200251767952866545325068468400824388216585304680188896797660667803838411751436298022801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e1258c11c3ab14af
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (92436353099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92436353099 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G029082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (92436353099 : Int) * (8926504985486088085364762298969386719121417957860396775545601134067266342077220023590652366976159786476371966754657200803453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (825133566778375908410994022079737234560188525406343138892574234804856669613928031224938652029568432937774364139398582116170928006450847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanH0) = N3.frac (825133566778375908410994022079737234560188525406343138892574234804856669613928031224938652029568432937774364139398582116170928006450847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (92436353099 : Int) * (389146953236570091268216974376888678436319707200251767952866545325068468400824388216585304680188896797660667803838411751436298022801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (35971325176775633836131560959647517384955115640814765124190184372892316681449727011878934111472438134407831846299748296195116664441028789010299 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanP6) = N3.frac (35971325176775633836131560959647517384955115640814765124190184372892316681449727011878934111472438134407831846299748296195116664441028789010299) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (35971325176775633836131560959647517384955115640814765124190184372892316681449727011878934111472438134407831846299748296195116664441028789010299 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (35971325176775633836131560959647517384955115640814765124190184372892316681449727011878934111472438134407831846299748296195116664441028789010299 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanP6) / (13 : Rat)) = N3.frac (35971325176775633836131560959647517384955115640814765124190184372892316681449727011878934111472438134407831846299748296195116664441028789010299) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((825133566778375908410994022079737234560188525406343138892574234804856669613928031224938652029568432937774364139398582116170928006450847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (35971325176775633836131560959647517384955115640814765124190184372892316681449727011878934111472438134407831846299748296195116664441028789010299 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12967828555618051205939086765056472078384432104641109885372080423786699527980459509866165034611431642156116099291876061400965340859989995748637857083465626617901 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanH0) - ((q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanP6) / (13 : Rat))) = N3.frac (12967828555618051205939086765056472078384432104641109885372080423786699527980459509866165034611431642156116099291876061400965340859989995748637857083465626617901) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((825133566778375908410994022079737234560188525406343138892574234804856669613928031224938652029568432937774364139398582116170928006450847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (35971325176775633836131560959647517384955115640814765124190184372892316681449727011878934111472438134407831846299748296195116664441028789010299 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12967828555618300487222561820198956470101882461936587624323471270109010165958163653620767481219623963169508603288147507675660198115682627907122433412973467989971 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanH0) + ((q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanP6) / (13 : Rat))) = N3.frac (12967828555618300487222561820198956470101882461936587624323471270109010165958163653620767481219623963169508603288147507675660198115682627907122433412973467989971) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23109088275 : Int) * 1099511627776 - (92436353099 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G029082F02AtanUp - q11EdgeS003G029082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12967828555618300487222561820198956470101882461936587624323471270109010165958163653620767481219623963169508603288147507675660198115682627907122433412973467989971 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12967828555758919650671545690261540517317915638179033227659814895599460891204488523595903823577943151582003599129041911788023959444008081971595974224595308967891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanH0) + ((q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G029082F02AtanUp - q11EdgeS003G029082F02AtanDown)) = N3.frac (12967828555758919650671545690261540517317915638179033227659814895599460891204488523595903823577943151582003599129041911788023959444008081971595974224595308967891) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G029082F02AtanSeries.lo = N3.frac (12967828555618051205939086765056472078384432104641109885372080423786699527980459509866165034611431642156116099291876061400965340859989995748637857083465626617901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b55b4563b1740d69
  have hBridge52 : q11EdgeS003G029082F02AtanSeries.hi = N3.frac (12967828555758919650671545690261540517317915638179033227659814895599460891204488523595903823577943151582003599129041911788023959444008081971595974224595308967891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8551d80aaa84d27f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12967828555618051205939086765056472078384432104641109885372080423786699527980459509866165034611431642156116099291876061400965340859989995748637857083465626617901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12967828555618051205939086765056472078384432104641109885372080423786699527980459509866165034611431642156116099291876061400965340859989995748637857083465626617901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanH0) - ((q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanP6) / (13 : Rat))) = q11EdgeS003G029082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12967828555758919650671545690261540517317915638179033227659814895599460891204488523595903823577943151582003599129041911788023959444008081971595974224595308967891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12967828555758919650671545690261540517317915638179033227659814895599460891204488523595903823577943151582003599129041911788023959444008081971595974224595308967891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanH0) + ((q11EdgeS003G029082F02AtanDown * q11EdgeS003G029082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G029082F02AtanUp - q11EdgeS003G029082F02AtanDown)) = q11EdgeS003G029082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5583350f79906be9 : q11EdgeS003G029082F02AtanShifted.lo = N3.frac (12967828555618051205939086765056472078384432104641109885372080423786699527980459509866165034611431642156116099291876061400965340859989995748637857083465626617901) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7266ab4c42fceb1 : q11EdgeS003G029082F02AtanShifted.hi = N3.frac (12967828555758919650671545690261540517317915638179033227659814895599460891204488523595903823577943151582003599129041911788023959444008081971595974224595308967891) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F02AtanShifted_exact : atanS q11EdgeS003G029082F02AtanReduced = q11EdgeS003G029082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G029082F02AtanReduced q11EdgeS003G029082F02AtanRatio q11EdgeS003G029082F02AtanIndex q11EdgeS003G029082F02AtanSeries q11EdgeS003G029082F02AtanShifted
    q11EdgeS003G029082F02AtanIndex_exact q11EdgeS003G029082F02AtanRatio_exact q11EdgeS003G029082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F02AtanSeries.lo = N3.frac (12967828555618051205939086765056472078384432104641109885372080423786699527980459509866165034611431642156116099291876061400965340859989995748637857083465626617901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b55b4563b1740d69
  have hBridge5 : q11EdgeS003G029082F02AtanSeries.hi = N3.frac (12967828555758919650671545690261540517317915638179033227659814895599460891204488523595903823577943151582003599129041911788023959444008081971595974224595308967891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8551d80aaa84d27f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12967828555618051205939086765056472078384432104641109885372080423786699527980459509866165034611431642156116099291876061400965340859989995748637857083465626617901 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12967828555618051205939086765056472078384432104641109885372080423786699527980459509866165034611431642156116099291876061400965340859989995748637857083465626617901 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G029082F02AtanSeries.lo) = N3.frac (12967828555618051205939086765056472078384432104641109885372080423786699527980459509866165034611431642156116099291876061400965340859989995748637857083465626617901) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12967828555758919650671545690261540517317915638179033227659814895599460891204488523595903823577943151582003599129041911788023959444008081971595974224595308967891 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12967828555758919650671545690261540517317915638179033227659814895599460891204488523595903823577943151582003599129041911788023959444008081971595974224595308967891 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G029082F02AtanSeries.hi) = N3.frac (12967828555758919650671545690261540517317915638179033227659814895599460891204488523595903823577943151582003599129041911788023959444008081971595974224595308967891) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G029082F02AtanShifted.lo = N3.frac (12967828555618051205939086765056472078384432104641109885372080423786699527980459509866165034611431642156116099291876061400965340859989995748637857083465626617901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5583350f79906be9
  have hBridge17 : q11EdgeS003G029082F02AtanShifted.hi = N3.frac (12967828555758919650671545690261540517317915638179033227659814895599460891204488523595903823577943151582003599129041911788023959444008081971595974224595308967891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7266ab4c42fceb1
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12967828555618051205939086765056472078384432104641109885372080423786699527980459509866165034611431642156116099291876061400965340859989995748637857083465626617901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12967828555618051205939086765056472078384432104641109885372080423786699527980459509866165034611431642156116099291876061400965340859989995748637857083465626617901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G029082F02AtanSeries.lo) = q11EdgeS003G029082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12967828555758919650671545690261540517317915638179033227659814895599460891204488523595903823577943151582003599129041911788023959444008081971595974224595308967891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12967828555758919650671545690261540517317915638179033227659814895599460891204488523595903823577943151582003599129041911788023959444008081971595974224595308967891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G029082F02AtanSeries.hi) = q11EdgeS003G029082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G029082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f16ffad3a1f52595 : q11EdgeS003G029082F02AtanPositive.lo = N3.frac (4384932895028362667803989597874914932373322559067455387038756895334838889302430890603281251498711159575327545086788294819926855828381201453483514286763880304986904753313968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd0f7d6ad380461f : q11EdgeS003G029082F02AtanPositive.hi = N3.frac (4384932895031049520173403373351495108258749706690030703200246167539240846693015131135722786889696267981309357513758851106918726698029013807545852486660650265415781492070780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F02AtanPositive_exact : atanP q11EdgeS003G029082F02AtanMagnitude = q11EdgeS003G029082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G029082F02AtanMagnitude q11EdgeS003G029082F02AtanReduced q11EdgeS003G029082F02AtanShifted q11EdgeS003G029082F02AtanPositive
    q11EdgeS003G029082F02AtanReduced_exact q11EdgeS003G029082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F02AtanMagnitude = N3.frac (24925517687378944145429) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (1 : Int) * 2095497579050000000000 < (24925517687378944145429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22830020108328944145428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G029082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G029082F02AtanShifted.lo = N3.frac (12967828555618051205939086765056472078384432104641109885372080423786699527980459509866165034611431642156116099291876061400965340859989995748637857083465626617901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5583350f79906be9
  have hBridge24 : q11EdgeS003G029082F02AtanShifted.hi = N3.frac (12967828555758919650671545690261540517317915638179033227659814895599460891204488523595903823577943151582003599129041911788023959444008081971595974224595308967891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7266ab4c42fceb1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12967828555758919650671545690261540517317915638179033227659814895599460891204488523595903823577943151582003599129041911788023959444008081971595974224595308967891 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4384932895028362667803989597874914932373322559067455387038756895334838889302430890603281251498711159575327545086788294819926855828381201453483514286763880304986904753313968057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082F02AtanShifted.hi) = N3.frac (4384932895028362667803989597874914932373322559067455387038756895334838889302430890603281251498711159575327545086788294819926855828381201453483514286763880304986904753313968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12967828555618051205939086765056472078384432104641109885372080423786699527980459509866165034611431642156116099291876061400965340859989995748637857083465626617901 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4384932895031049520173403373351495108258749706690030703200246167539240846693015131135722786889696267981309357513758851106918726698029013807545852486660650265415781492070780999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082F02AtanShifted.lo) = N3.frac (4384932895031049520173403373351495108258749706690030703200246167539240846693015131135722786889696267981309357513758851106918726698029013807545852486660650265415781492070780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G029082F02AtanPositive.lo = N3.frac (4384932895028362667803989597874914932373322559067455387038756895334838889302430890603281251498711159575327545086788294819926855828381201453483514286763880304986904753313968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f16ffad3a1f52595
  have hBridge46 : q11EdgeS003G029082F02AtanPositive.hi = N3.frac (4384932895031049520173403373351495108258749706690030703200246167539240846693015131135722786889696267981309357513758851106918726698029013807545852486660650265415781492070780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd0f7d6ad380461f
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4384932895028362667803989597874914932373322559067455387038756895334838889302430890603281251498711159575327545086788294819926855828381201453483514286763880304986904753313968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4384932895028362667803989597874914932373322559067455387038756895334838889302430890603281251498711159575327545086788294819926855828381201453483514286763880304986904753313968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082F02AtanShifted.hi) = q11EdgeS003G029082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4384932895031049520173403373351495108258749706690030703200246167539240846693015131135722786889696267981309357513758851106918726698029013807545852486660650265415781492070780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4384932895031049520173403373351495108258749706690030703200246167539240846693015131135722786889696267981309357513758851106918726698029013807545852486660650265415781492070780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082F02AtanShifted.lo) = q11EdgeS003G029082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G029082F02AtanValue_exact : atanI q11EdgeS003G029082F02AtanArgument = q11EdgeS003G029082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G029082F02AtanArgument q11EdgeS003G029082F02AtanMagnitude q11EdgeS003G029082F02AtanPositive q11EdgeS003G029082F02AtanValue
    q11EdgeS003G029082F02AtanMagnitude_exact q11EdgeS003G029082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F02AtanArgument = N3.frac (24925517687378944145429) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (0 : Int) * 2095497579050000000000 ≤ (24925517687378944145429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24925517687378944145429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G029082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082F02AtanPositive.lo = N3.frac (4384932895028362667803989597874914932373322559067455387038756895334838889302430890603281251498711159575327545086788294819926855828381201453483514286763880304986904753313968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f16ffad3a1f52595
  have hBridge10 : q11EdgeS003G029082F02AtanPositive.hi = N3.frac (4384932895031049520173403373351495108258749706690030703200246167539240846693015131135722786889696267981309357513758851106918726698029013807545852486660650265415781492070780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd0f7d6ad380461f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1634889328937 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4384932895028362667803989597874914932373322559067455387038756895334838889302430890603281251498711159575327545086788294819926855828381201453483514286763880304986904753313968057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1498685146012271171492117107680951781134419931314390344708557851902167880578705876503076210264756656911380613467950304766272524720433724574494750944682194880112748749737951232 rfl
  have hInt13 : (4384932895028362667803989597874914932373322559067455387038756895334838889302430890603281251498711159575327545086788294819926855828381201453483514286763880304986904753313968057 : Int) * 1099511627776 < ((1634889328937 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1450312452641363039202765490191032295097552887965806724136939341615639056602265429991261815911650398265853200262568563205931301701754426027248919560586643519887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G029082F02AtanPositive.lo) = N3.frac (1634889328937) 1099511627776 := root129_rdn_cert (1634889328937 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1634889328939 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4384932895031049520173403373351495108258749706690030703200246167539240846693015131135722786889696267981309357513758851106918726698029013807545852486660650265415781492070780999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1503912969646579709929693863367352864460881469911103041686608621506232666875244083303487323725232838763248267272093991160131571550729494317874294795186726585878453218101428223 rfl
  have hInt17 : (4384932895031049520173403373351495108258749706690030703200246167539240846693015131135722786889696267981309357513758851106918726698029013807545852486660650265415781492070780999 : Int) * 1099511627776 ≤ (1634889328939 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1445084629007054500765188734504631211771091349369094027158888572011574270305727223190850702451174216413985546458424876812072254871458656283869375710082111814121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G029082F02AtanPositive.hi) = N3.frac (1634889328939) 1099511627776 := root129_rup_cert (1634889328939 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G029082F02AtanValue.lo = N3.frac (1634889328937) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G029082F02AtanValue.hi = N3.frac (1634889328939) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1634889328937 : Int) * 1099511627776 = (1634889328937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G029082F02AtanPositive.lo) = q11EdgeS003G029082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1634889328939 : Int) * 1099511627776 = (1634889328939 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G029082F02AtanPositive.hi) = q11EdgeS003G029082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G029082F02 : EV := ⟨⟨((930820777763 : Rat) / 274877906944), ((930820777843 : Rat) / 274877906944)⟩, ⟨((3467927042187 : Rat) / 2199023255552), ((3467927042319 : Rat) / 2199023255552)⟩, ⟨((1634889328937 : Rat) / 1099511627776), ((1634889328939 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G029082F02AtU_exact : edge q11EdgeS003G029082F02U q11EdgeS003G029082Y = q11EdgeS003G029082F02 := by
  refine q11Edge082_exact q11EdgeS003G029082F02U q11EdgeS003G029082Y q11EdgeS003G029082F02LogArgument q11EdgeS003G029082F02AtanArgument q11EdgeS003G029082F02LogValue q11EdgeS003G029082F02AtanValue q11EdgeS003G029082F02
    q11EdgeS003G029082F02LogArgument_exact q11EdgeS003G029082F02AtanArgument_exact q11EdgeS003G029082F02LogValue_exact q11EdgeS003G029082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F02U = N3.frac (24925517687378944145429) (5167468587700631605000) := rfl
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
  have hInt18 : (0 : Int) * 5167468587700631605000 ≤ (24925517687378944145429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24925517687378944145429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G029082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1033493717540126321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033493717540126320 rfl
  have hInt22 : (0 : Int) * 1033493717540126321 ≤ (419099515810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419099515810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G029082F02LogValue.lo = N3.frac (3467927042187) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G029082F02LogValue.hi = N3.frac (3467927042319) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3467927042187 : Int) * (2199023255552 : Int) = (3467927042187 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F02LogValue.lo) = N3.frac (3467927042187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3467927042319 : Int) * (2199023255552 : Int) = (3467927042319 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F02LogValue.hi) = N3.frac (3467927042319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G029082F02AtanValue.lo = N3.frac (1634889328937) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G029082F02AtanValue.hi = N3.frac (1634889328939) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3467927042187 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1268903786635 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F02LogValue.lo) - (1 : Rat)) = N3.frac (1268903786635) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2272676719337627707598744584192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24925517687378944145429 : Int) * (1268903786635 : Int) * (2272676719337627707598744584192000 : Int) = (6325616755470562074860604445308283 : Int) * 5167468587700631605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F02LogValue.lo) - (1 : Rat))) = N3.frac (6325616755470562074860604445308283) (2272676719337627707598744584192000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (419099515810000000 : Int) * (1634889328937 : Int) * (8877643434912608232807596032 : Int) = (5352979110628379078077890625 : Int) * 1033493717540126321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G029082Y * q11EdgeS003G029082F02AtanValue.lo) = N3.frac (5352979110628379078077890625) (8877643434912608232807596032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2272676719337627707598744584192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (15252863888171998037575467008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6325616755470562074860604445308283 : Int) * 8877643434912608232807596032 + (5352979110628379078077890625 : Int) * 2272676719337627707598744584192000) * (15252863888171998037575467008000 : Int) = (51650868508667296099654660706767 : Int) * 2272676719337627707598744584192000 * 8877643434912608232807596032 := rfl
  have hBridge57 : ((q11EdgeS003G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F02AtanValue.lo)) = N3.frac (51650868508667296099654660706767) (15252863888171998037575467008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3467927042319 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1268903786767 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F02LogValue.hi) - (1 : Rat)) = N3.frac (1268903786767) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24925517687378944145429 : Int) * (1268903786767 : Int) * (11363383596688138537993722920960000 : Int) = (31628083780642978709037042853738043 : Int) * 5167468587700631605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F02LogValue.hi) - (1 : Rat))) = N3.frac (31628083780642978709037042853738043) (11363383596688138537993722920960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (419099515810000000 : Int) * (1634889328939 : Int) * (8877643434912608232807596032 : Int) = (5352979110634927508012421875 : Int) * 1033493717540126321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G029082Y * q11EdgeS003G029082F02AtanValue.hi) = N3.frac (5352979110634927508012421875) (8877643434912608232807596032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31628083780642978709037042853738043 : Int) * 8877643434912608232807596032 + (5352979110634927508012421875 : Int) * 11363383596688138537993722920960000) * (11363383596688138537993722920960000 : Int) = (38479897042255685919292942853738043 : Int) * 11363383596688138537993722920960000 * 8877643434912608232807596032 := rfl
  have hBridge77 : ((q11EdgeS003G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F02AtanValue.hi)) = N3.frac (38479897042255685919292942853738043) (11363383596688138537993722920960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15252863888171998037575467008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3723283111052 : Int) * 15252863888171998037575467008000 ≤ (51650868508667296099654660706767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3174420333048308384344615944192 rfl
  have hInt80 : (51650868508667296099654660706767 : Int) * 1099511627776 < ((3723283111052 : Int)+1) * 15252863888171998037575467008000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12078443555123689653230851063807 rfl
  have hBridge81 : (rdn ((q11EdgeS003G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F02AtanValue.lo))) = N3.frac (3723283111052) 1099511627776 := root129_rdn_cert (3723283111052 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11363383596688138537993722920960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3723283111372 : Int)-1) * 11363383596688138537993722920960000 < (38479897042255685919292942853738043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4240013001626786883235234990522367 rfl
  have hInt84 : (38479897042255685919292942853738043 : Int) * 1099511627776 ≤ (3723283111372 : Int) * 11363383596688138537993722920960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7123370595061351654758487930437632 rfl
  have hBridge85 : (rup ((q11EdgeS003G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F02AtanValue.hi))) = N3.frac (3723283111372) 1099511627776 := root129_rup_cert (3723283111372 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G029082F02.g.lo = N3.frac (930820777763) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3723283111052 : Int) * 274877906944 = (930820777763 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F02AtanValue.lo))) = q11EdgeS003G029082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G029082F02.g.hi = N3.frac (930820777843) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3723283111372 : Int) * 274877906944 = (930820777843 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F02AtanValue.hi))) = q11EdgeS003G029082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G029082F02.l.lo = N3.frac (3467927042187) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3467927042187 : Int) * 2199023255552 = (3467927042187 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F02LogValue.lo) = q11EdgeS003G029082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G029082F02.l.hi = N3.frac (3467927042319) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3467927042319 : Int) * 2199023255552 = (3467927042319 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F02LogValue.hi) = q11EdgeS003G029082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G029082F02.a.lo = N3.frac (1634889328937) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1634889328937 : Int) * 1099511627776 = (1634889328937 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G029082F02AtanValue.lo = q11EdgeS003G029082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G029082F02.a.hi = N3.frac (1634889328939) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1634889328939 : Int) * 1099511627776 = (1634889328939 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G029082F02AtanValue.hi = q11EdgeS003G029082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G029082F02_exact : edge (q11EdgeS003G029082X + frequencyEdge 2) q11EdgeS003G029082Y = q11EdgeS003G029082F02 := by
  rw [q11EdgeS003G029082F02U_exact]
  exact q11EdgeS003G029082F02AtU_exact

end Li2Lean.P0.Q11Data
end
