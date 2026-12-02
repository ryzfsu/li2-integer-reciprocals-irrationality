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
def q11EdgeS003G029082P02U : Rat := ((9423111924277049330429 : Rat) / 5167468587700631605000)
def q11EdgeS003G029082P02LogArgument : Rat := ((93186148441256726473182708202283157225324041 : Rat) / 26702731604872760189284668915924876025000000)
def q11EdgeS003G029082P02AtanArgument : Rat := ((9423111924277049330429 : Rat) / 2095497579050000000000)
theorem q11EdgeS003G029082P02U_exact : q11EdgeS003G029082X - pinnedEdge 2 = q11EdgeS003G029082P02U := by
  have hBridge1 : q11EdgeS003G029082X = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12006846218127365132929 : Int) * 32 - (16 : Int) * 5167468587700631605000) * (5167468587700631605000 : Int) = (9423111924277049330429 : Int) * 5167468587700631605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G029082X - pinnedEdge 2) = N3.frac (9423111924277049330429) (5167468587700631605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G029082P02U = N3.frac (9423111924277049330429) (5167468587700631605000) := rfl
  have hInt9 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9423111924277049330429 : Int) * 5167468587700631605000 = (9423111924277049330429 : Int) * 5167468587700631605000 := rfl
  have hBridge12 : (q11EdgeS003G029082X - pinnedEdge 2) = q11EdgeS003G029082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G029082P02LogArgument_exact : q11EdgeS003G029082P02U ^ 2 + q11EdgeS003G029082Y ^ 2 = q11EdgeS003G029082P02LogArgument := by
  have hBridge1 : q11EdgeS003G029082P02U = N3.frac (9423111924277049330429) (5167468587700631605000) := rfl
  have hInt2 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9423111924277049330429 : Int) * (9423111924277049330429 : Int) * (26702731604872760189284668915924876025000000 : Int) = (88795038337452315474280208202283157225324041 : Int) * 5167468587700631605000 * 5167468587700631605000 := rfl
  have hBridge6 : (q11EdgeS003G029082P02U * q11EdgeS003G029082P02U) = N3.frac (88795038337452315474280208202283157225324041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P02U ^ 2) = (q11EdgeS003G029082P02U * q11EdgeS003G029082P02U) := pow_two q11EdgeS003G029082P02U
  have hBridge8 : (q11EdgeS003G029082P02U ^ 2) = N3.frac (88795038337452315474280208202283157225324041) (26702731604872760189284668915924876025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((88795038337452315474280208202283157225324041 : Int) * 1068109264194910407571386756636995041 + (175644404152176439956100000000000000 : Int) * 26702731604872760189284668915924876025000000) * (26702731604872760189284668915924876025000000 : Int) = (93186148441256726473182708202283157225324041 : Int) * 26702731604872760189284668915924876025000000 * 1068109264194910407571386756636995041 := rfl
  have hBridge21 : ((q11EdgeS003G029082P02U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = N3.frac (93186148441256726473182708202283157225324041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G029082P02LogArgument = N3.frac (93186148441256726473182708202283157225324041) (26702731604872760189284668915924876025000000) := rfl
  have hInt23 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93186148441256726473182708202283157225324041 : Int) * 26702731604872760189284668915924876025000000 = (93186148441256726473182708202283157225324041 : Int) * 26702731604872760189284668915924876025000000 := rfl
  have hBridge26 : ((q11EdgeS003G029082P02U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = q11EdgeS003G029082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G029082P02AtanArgument_exact : q11EdgeS003G029082P02U / q11EdgeS003G029082Y = q11EdgeS003G029082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G029082P02U = N3.frac (9423111924277049330429) (5167468587700631605000) := rfl
  have hBridge2 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (419099515810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9423111924277049330429 : Int) * 1033493717540126321 * (2095497579050000000000 : Int) = (9423111924277049330429 : Int) * 5167468587700631605000 * (419099515810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G029082P02U / q11EdgeS003G029082Y) = N3.frac (9423111924277049330429) (2095497579050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G029082P02AtanArgument = N3.frac (9423111924277049330429) (2095497579050000000000) := rfl
  have hInt10 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9423111924277049330429 : Int) * 2095497579050000000000 = (9423111924277049330429 : Int) * 2095497579050000000000 := rfl
  have hBridge13 : (q11EdgeS003G029082P02U / q11EdgeS003G029082Y) = q11EdgeS003G029082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G029082P02LogK : Int := 2
def q11EdgeS003G029082P02LogDown : Rat := ((959258169491 : Rat) / 1099511627776)
def q11EdgeS003G029082P02LogUp : Rat := ((239814542373 : Rat) / 274877906944)
def q11EdgeS003G029082P02LogY : Rat := ((-140253458285 : Rat) / 2058769797267)
theorem q11EdgeS003G029082P02LogK_exact : logRed q11EdgeS003G029082P02LogArgument = q11EdgeS003G029082P02LogK := by
  have hBridge1 : q11EdgeS003G029082P02LogArgument = N3.frac (93186148441256726473182708202283157225324041) (26702731604872760189284668915924876025000000) := rfl
  have hInt2 : (26702731604872760189284668915924876025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1892846908614795212930482946035871723506439 : Int) * 93186148441256726473182708202283157225324041 + (6605583114596590181218102838405834036862101 : Int) * 26702731604872760189284668915924876025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G029082P02LogArgument.num = (93186148441256726473182708202283157225324041 : Int) ∧ q11EdgeS003G029082P02LogArgument.den = (26702731604872760189284668915924876025000000 : Nat) := N3.canonical hInt2 (-1892846908614795212930482946035871723506439) (6605583114596590181218102838405834036862101) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 93186148441256726473182708202283157225324041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (93186148441256726473182708202283157225324041 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 93186148441256726473182708202283157225324041 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (93186148441256726473182708202283157225324041 : Int) * 1 * (106810926419491040757138675663699504100000000 : Int) = (93186148441256726473182708202283157225324041 : Int) * 26702731604872760189284668915924876025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G029082P02LogArgument / pow2z (2 : Int)) = N3.frac (93186148441256726473182708202283157225324041) (106810926419491040757138675663699504100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (93186148441256726473182708202283157225324041 : Int) * 3 ≤ (4 : Int) * 106810926419491040757138675663699504100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147685260354193983609006578047948544724027877 rfl
  have hBridge42 : (q11EdgeS003G029082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (106810926419491040757138675663699504100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106810926419491040757138675663699504099999999 rfl
  have hInt45 : (2 : Int) * 106810926419491040757138675663699504100000000 ≤ (93186148441256726473182708202283157225324041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65936592484788097905270773279450463475972123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G029082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G029082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G029082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 93186148441256726473182708202283157225324041 : Int) - (Nat.log2 26702731604872760189284668915924876025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G029082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G029082P02LogDown_exact : rdn (q11EdgeS003G029082P02LogArgument / pow2z q11EdgeS003G029082P02LogK) = q11EdgeS003G029082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G029082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G029082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P02LogArgument = N3.frac (93186148441256726473182708202283157225324041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (106810926419491040757138675663699504100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93186148441256726473182708202283157225324041 : Int) * 1 * (106810926419491040757138675663699504100000000 : Int) = (93186148441256726473182708202283157225324041 : Int) * 26702731604872760189284668915924876025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P02LogArgument / pow2z q11EdgeS003G029082P02LogK) = N3.frac (93186148441256726473182708202283157225324041) (106810926419491040757138675663699504100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (106810926419491040757138675663699504100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (959258169491 : Int) * 106810926419491040757138675663699504100000000 ≤ (93186148441256726473182708202283157225324041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23281899070990398948045060434122515876162816 rfl
  have hInt18 : (93186148441256726473182708202283157225324041 : Int) * 1099511627776 < ((959258169491 : Int)+1) * 106810926419491040757138675663699504100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83529027348500641809093615229576988223837183 rfl
  have hBridge19 : (rdn (q11EdgeS003G029082P02LogArgument / pow2z q11EdgeS003G029082P02LogK)) = N3.frac (959258169491) 1099511627776 := root129_rdn_cert (959258169491 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082P02LogDown = N3.frac (959258169491) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (959258169491 : Int) * 1099511627776 = (959258169491 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G029082P02LogArgument / pow2z q11EdgeS003G029082P02LogK)) = q11EdgeS003G029082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082P02LogUp_exact : rup (q11EdgeS003G029082P02LogArgument / pow2z q11EdgeS003G029082P02LogK) = q11EdgeS003G029082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G029082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G029082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P02LogArgument = N3.frac (93186148441256726473182708202283157225324041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (106810926419491040757138675663699504100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93186148441256726473182708202283157225324041 : Int) * 1 * (106810926419491040757138675663699504100000000 : Int) = (93186148441256726473182708202283157225324041 : Int) * 26702731604872760189284668915924876025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P02LogArgument / pow2z q11EdgeS003G029082P02LogK) = N3.frac (93186148441256726473182708202283157225324041) (106810926419491040757138675663699504100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (106810926419491040757138675663699504100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((959258169492 : Int)-1) * 106810926419491040757138675663699504100000000 < (93186148441256726473182708202283157225324041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23281899070990398948045060434122515876162815 rfl
  have hInt18 : (93186148441256726473182708202283157225324041 : Int) * 1099511627776 ≤ (959258169492 : Int) * 106810926419491040757138675663699504100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83529027348500641809093615229576988223837184 rfl
  have hBridge19 : (rup (q11EdgeS003G029082P02LogArgument / pow2z q11EdgeS003G029082P02LogK)) = N3.frac (959258169492) 1099511627776 := root129_rup_cert (959258169492 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082P02LogUp = N3.frac (239814542373) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (959258169492 : Int) * 274877906944 = (239814542373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G029082P02LogArgument / pow2z q11EdgeS003G029082P02LogK)) = q11EdgeS003G029082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082P02LogY_exact : logCoordinate q11EdgeS003G029082P02LogDown = q11EdgeS003G029082P02LogY := by
  have hBridge1 : q11EdgeS003G029082P02LogDown = N3.frac (959258169491) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((959258169491 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-140253458285 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G029082P02LogDown - (1 : Rat)) = N3.frac (-140253458285) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((959258169491 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2058769797267 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G029082P02LogDown + (1 : Rat)) = N3.frac (2058769797267) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140253458285 : Int) * 1099511627776 * (2058769797267 : Int) = (-140253458285 : Int) * 1099511627776 * (2058769797267 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G029082P02LogDown - (1 : Rat)) / (q11EdgeS003G029082P02LogDown + (1 : Rat))) = N3.frac (-140253458285) (2058769797267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G029082P02LogDown = ((q11EdgeS003G029082P02LogDown - (1 : Rat)) / (q11EdgeS003G029082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G029082P02LogDown = N3.frac (-140253458285) (2058769797267) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G029082P02LogY = N3.frac (-140253458285) (2058769797267) := rfl
  have hInt23 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140253458285 : Int) * 2058769797267 = (-140253458285 : Int) * 2058769797267 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G029082P02LogDown = q11EdgeS003G029082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G029082P02LogH0 : Rat := ((35165804962814380320949391640581098242499968642391357220762128443478747637187091416494592658708449568401550893317744259612116 : Rat) / 35111335969561585523288780310316111436487666588058899453862638102497089170546788275401932229108086452074376618724999183833191)
def q11EdgeS003G029082P02LogH1 : Rat := ((2768995124386928113218920610500621853779543668055555240163060488493449932474670043723758594588424293 : Rat) / 8283841442846409436617835294959077501810113239188947994537642136672813293201377927916474203960970319)
def q11EdgeS003G029082P02LogH2 : Rat := ((1960914714120916092580847672871934026188834337703191254780939330721320708896 : Rat) / 9772061807860130417789161171700820444468166905572651441740787059215315686355)
def q11EdgeS003G029082P02LogH3 : Rat := ((66110942867472646221299102812917574694452787534477 : Rat) / 461105841464904716952379750262923537403019219315039)
def q11EdgeS003G029082P02LogH4 : Rat := ((1733366783428702489023452 : Rat) / 15541287953175615695787393)
def q11EdgeS003G029082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082P02LogP1 : Rat := ((19671032560902235141225 : Rat) / 4238533078138804280669289)
def q11EdgeS003G029082P02LogP2 : Rat := ((386949522012075947280440374822061295694500625 : Rat) / 17965162654476807153988821438815202755961787765521)
def q11EdgeS003G029082P02LogP3 : Rat := ((7611696646925102128785897652713365730180084014681884255852725765625 : Rat) / 76145936165143873385370087052214185281570131731734946299278860201677784569)
def q11EdgeS003G029082P02LogP4 : Rat := ((149729932585374048055873034476514882132044846850356966584699213915388691813949868125390625 : Rat) / 322747069201808159868227349154249772797796619708660311475492550779460258176677062126615878076401441)
def q11EdgeS003G029082P02LogP5 : Rat := ((2945342379228589485957857844030667345695604100399805048806515548924224742919110519661792207786931936555166015625 : Rat) / 1367974128684217617790471960142186159863155841093203874825817068928458019631693049690984372562652718911988699430844124045449)
def q11EdgeS003G029082P02LogP6 : Rat := ((57937925844810842858629968379199397022014487283708743394111263690207112464703258786256897705789463898309772010052156700110742431640625 : Rat) / 5798203594466165654461486886707806598294874021219830182246385421498112323585925635429196699932516694394540278566538843609091494945751468659974515761)
theorem q11EdgeS003G029082P02LogH6_exact : hsum (q11EdgeS003G029082P02LogY ^ 2) 6 0 = q11EdgeS003G029082P02LogH6 := by
  have hBridge1 : q11EdgeS003G029082P02LogY = N3.frac (-140253458285) (2058769797267) := rfl
  have hInt2 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140253458285 : Int) * (-140253458285 : Int) * (4238533078138804280669289 : Int) = (19671032560902235141225 : Int) * 2058769797267 * 2058769797267 := rfl
  have hBridge6 : (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) = N3.frac (19671032560902235141225) (4238533078138804280669289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P02LogY ^ 2) = (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) := pow_two q11EdgeS003G029082P02LogY
  have hBridge8 : (q11EdgeS003G029082P02LogY ^ 2) = N3.frac (19671032560902235141225) (4238533078138804280669289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G029082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G029082P02LogH5_exact : hsum (q11EdgeS003G029082P02LogY ^ 2) 5 1 = q11EdgeS003G029082P02LogH5 := by
  have hBridge1 : q11EdgeS003G029082P02LogY = N3.frac (-140253458285) (2058769797267) := rfl
  have hInt2 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140253458285 : Int) * (-140253458285 : Int) * (4238533078138804280669289 : Int) = (19671032560902235141225 : Int) * 2058769797267 * 2058769797267 := rfl
  have hBridge6 : (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) = N3.frac (19671032560902235141225) (4238533078138804280669289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P02LogY ^ 2) = (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) := pow_two q11EdgeS003G029082P02LogY
  have hBridge8 : (q11EdgeS003G029082P02LogY ^ 2) = N3.frac (19671032560902235141225) (4238533078138804280669289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19671032560902235141225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4238533078138804280669289 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G029082P02LogY ^ 2) * q11EdgeS003G029082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082P02LogY ^ 2) * q11EdgeS003G029082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082P02LogY ^ 2) * q11EdgeS003G029082P02LogH6)) = q11EdgeS003G029082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P02LogY ^ 2) 5 0 q11EdgeS003G029082P02LogH6 q11EdgeS003G029082P02LogH5 q11EdgeS003G029082P02LogH6_exact hBridge32
theorem q11EdgeS003G029082P02LogH4_exact : hsum (q11EdgeS003G029082P02LogY ^ 2) 4 2 = q11EdgeS003G029082P02LogH4 := by
  have hBridge1 : q11EdgeS003G029082P02LogY = N3.frac (-140253458285) (2058769797267) := rfl
  have hInt2 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140253458285 : Int) * (-140253458285 : Int) * (4238533078138804280669289 : Int) = (19671032560902235141225 : Int) * 2058769797267 * 2058769797267 := rfl
  have hBridge6 : (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) = N3.frac (19671032560902235141225) (4238533078138804280669289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P02LogY ^ 2) = (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) := pow_two q11EdgeS003G029082P02LogY
  have hBridge8 : (q11EdgeS003G029082P02LogY ^ 2) = N3.frac (19671032560902235141225) (4238533078138804280669289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P02LogH4 = N3.frac (1733366783428702489023452) (15541287953175615695787393) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46623863859526847087362179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19671032560902235141225 : Int) * (1 : Int) * (46623863859526847087362179 : Int) = (19671032560902235141225 : Int) * 4238533078138804280669289 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G029082P02LogY ^ 2) * q11EdgeS003G029082P02LogH5) = N3.frac (19671032560902235141225) (46623863859526847087362179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46623863859526847087362179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15541287953175615695787393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46623863859526847087362179 + (19671032560902235141225 : Int) * 9) * (15541287953175615695787393 : Int) = (1733366783428702489023452 : Int) * 9 * 46623863859526847087362179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082P02LogY ^ 2) * q11EdgeS003G029082P02LogH5)) = N3.frac (1733366783428702489023452) (15541287953175615695787393) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15541287953175615695787393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15541287953175615695787393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1733366783428702489023452 : Int) * 15541287953175615695787393 = (1733366783428702489023452 : Int) * 15541287953175615695787393 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082P02LogY ^ 2) * q11EdgeS003G029082P02LogH5)) = q11EdgeS003G029082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P02LogY ^ 2) 4 1 q11EdgeS003G029082P02LogH5 q11EdgeS003G029082P02LogH4 q11EdgeS003G029082P02LogH5_exact hBridge32
theorem q11EdgeS003G029082P02LogH3_exact : hsum (q11EdgeS003G029082P02LogY ^ 2) 3 3 = q11EdgeS003G029082P02LogH3 := by
  have hBridge1 : q11EdgeS003G029082P02LogY = N3.frac (-140253458285) (2058769797267) := rfl
  have hInt2 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140253458285 : Int) * (-140253458285 : Int) * (4238533078138804280669289 : Int) = (19671032560902235141225 : Int) * 2058769797267 * 2058769797267 := rfl
  have hBridge6 : (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) = N3.frac (19671032560902235141225) (4238533078138804280669289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P02LogY ^ 2) = (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) := pow_two q11EdgeS003G029082P02LogY
  have hBridge8 : (q11EdgeS003G029082P02LogY ^ 2) = N3.frac (19671032560902235141225) (4238533078138804280669289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P02LogH3 = N3.frac (66110942867472646221299102812917574694452787534477) (461105841464904716952379750262923537403019219315039) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P02LogH4 = N3.frac (1733366783428702489023452) (15541287953175615695787393) := rfl
  have hInt19 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15541287953175615695787393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65872263066414959564625678608989076771859888473577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19671032560902235141225 : Int) * (1733366783428702489023452 : Int) * (65872263066414959564625678608989076771859888473577 : Int) = (34097114436812379524774886275499703227557008700 : Int) * 4238533078138804280669289 * 15541287953175615695787393 := rfl
  have hBridge23 : ((q11EdgeS003G029082P02LogY ^ 2) * q11EdgeS003G029082P02LogH4) = N3.frac (34097114436812379524774886275499703227557008700) (65872263066414959564625678608989076771859888473577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65872263066414959564625678608989076771859888473577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (461105841464904716952379750262923537403019219315039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65872263066414959564625678608989076771859888473577 + (34097114436812379524774886275499703227557008700 : Int) * 7) * (461105841464904716952379750262923537403019219315039 : Int) = (66110942867472646221299102812917574694452787534477 : Int) * 7 * 65872263066414959564625678608989076771859888473577 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082P02LogY ^ 2) * q11EdgeS003G029082P02LogH4)) = N3.frac (66110942867472646221299102812917574694452787534477) (461105841464904716952379750262923537403019219315039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (461105841464904716952379750262923537403019219315039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (461105841464904716952379750262923537403019219315039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66110942867472646221299102812917574694452787534477 : Int) * 461105841464904716952379750262923537403019219315039 = (66110942867472646221299102812917574694452787534477 : Int) * 461105841464904716952379750262923537403019219315039 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082P02LogY ^ 2) * q11EdgeS003G029082P02LogH4)) = q11EdgeS003G029082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P02LogY ^ 2) 3 2 q11EdgeS003G029082P02LogH4 q11EdgeS003G029082P02LogH3 q11EdgeS003G029082P02LogH4_exact hBridge32
theorem q11EdgeS003G029082P02LogH2_exact : hsum (q11EdgeS003G029082P02LogY ^ 2) 2 4 = q11EdgeS003G029082P02LogH2 := by
  have hBridge1 : q11EdgeS003G029082P02LogY = N3.frac (-140253458285) (2058769797267) := rfl
  have hInt2 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140253458285 : Int) * (-140253458285 : Int) * (4238533078138804280669289 : Int) = (19671032560902235141225 : Int) * 2058769797267 * 2058769797267 := rfl
  have hBridge6 : (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) = N3.frac (19671032560902235141225) (4238533078138804280669289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P02LogY ^ 2) = (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) := pow_two q11EdgeS003G029082P02LogY
  have hBridge8 : (q11EdgeS003G029082P02LogY ^ 2) = N3.frac (19671032560902235141225) (4238533078138804280669289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P02LogH2 = N3.frac (1960914714120916092580847672871934026188834337703191254780939330721320708896) (9772061807860130417789161171700820444468166905572651441740787059215315686355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P02LogH3 = N3.frac (66110942867472646221299102812917574694452787534477) (461105841464904716952379750262923537403019219315039) := rfl
  have hInt19 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (461105841464904716952379750262923537403019219315039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1954412361572026083557832234340164088893633381114530288348157411843063137271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19671032560902235141225 : Int) * (66110942867472646221299102812917574694452787534477 : Int) * (1954412361572026083557832234340164088893633381114530288348157411843063137271 : Int) = (1300470509778001804603087706353987459040191317732193286556383775651514325 : Int) * 4238533078138804280669289 * 461105841464904716952379750262923537403019219315039 := rfl
  have hBridge23 : ((q11EdgeS003G029082P02LogY ^ 2) * q11EdgeS003G029082P02LogH3) = N3.frac (1300470509778001804603087706353987459040191317732193286556383775651514325) (1954412361572026083557832234340164088893633381114530288348157411843063137271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1954412361572026083557832234340164088893633381114530288348157411843063137271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9772061807860130417789161171700820444468166905572651441740787059215315686355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1954412361572026083557832234340164088893633381114530288348157411843063137271 + (1300470509778001804603087706353987459040191317732193286556383775651514325 : Int) * 5) * (9772061807860130417789161171700820444468166905572651441740787059215315686355 : Int) = (1960914714120916092580847672871934026188834337703191254780939330721320708896 : Int) * 5 * 1954412361572026083557832234340164088893633381114530288348157411843063137271 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082P02LogY ^ 2) * q11EdgeS003G029082P02LogH3)) = N3.frac (1960914714120916092580847672871934026188834337703191254780939330721320708896) (9772061807860130417789161171700820444468166905572651441740787059215315686355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9772061807860130417789161171700820444468166905572651441740787059215315686355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9772061807860130417789161171700820444468166905572651441740787059215315686355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1960914714120916092580847672871934026188834337703191254780939330721320708896 : Int) * 9772061807860130417789161171700820444468166905572651441740787059215315686355 = (1960914714120916092580847672871934026188834337703191254780939330721320708896 : Int) * 9772061807860130417789161171700820444468166905572651441740787059215315686355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082P02LogY ^ 2) * q11EdgeS003G029082P02LogH3)) = q11EdgeS003G029082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P02LogY ^ 2) 2 3 q11EdgeS003G029082P02LogH3 q11EdgeS003G029082P02LogH2 q11EdgeS003G029082P02LogH3_exact hBridge32
theorem q11EdgeS003G029082P02LogH1_exact : hsum (q11EdgeS003G029082P02LogY ^ 2) 1 5 = q11EdgeS003G029082P02LogH1 := by
  have hBridge1 : q11EdgeS003G029082P02LogY = N3.frac (-140253458285) (2058769797267) := rfl
  have hInt2 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140253458285 : Int) * (-140253458285 : Int) * (4238533078138804280669289 : Int) = (19671032560902235141225 : Int) * 2058769797267 * 2058769797267 := rfl
  have hBridge6 : (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) = N3.frac (19671032560902235141225) (4238533078138804280669289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P02LogY ^ 2) = (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) := pow_two q11EdgeS003G029082P02LogY
  have hBridge8 : (q11EdgeS003G029082P02LogY ^ 2) = N3.frac (19671032560902235141225) (4238533078138804280669289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P02LogH1 = N3.frac (2768995124386928113218920610500621853779543668055555240163060488493449932474670043723758594588424293) (8283841442846409436617835294959077501810113239188947994537642136672813293201377927916474203960970319) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P02LogH2 = N3.frac (1960914714120916092580847672871934026188834337703191254780939330721320708896) (9772061807860130417789161171700820444468166905572651441740787059215315686355) := rfl
  have hInt19 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9772061807860130417789161171700820444468166905572651441740787059215315686355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8283841442846409436617835294959077501810113239188947994537642136672813293201377927916474203960970319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19671032560902235141225 : Int) * (1960914714120916092580847672871934026188834337703191254780939330721320708896 : Int) * (8283841442846409436617835294959077501810113239188947994537642136672813293201377927916474203960970319 : Int) = (7714643438124967679642178847596019842839254992572575317179776269178834740877401084933859934767520 : Int) * 4238533078138804280669289 * 9772061807860130417789161171700820444468166905572651441740787059215315686355 := rfl
  have hBridge23 : ((q11EdgeS003G029082P02LogY ^ 2) * q11EdgeS003G029082P02LogH2) = N3.frac (7714643438124967679642178847596019842839254992572575317179776269178834740877401084933859934767520) (8283841442846409436617835294959077501810113239188947994537642136672813293201377927916474203960970319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8283841442846409436617835294959077501810113239188947994537642136672813293201377927916474203960970319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8283841442846409436617835294959077501810113239188947994537642136672813293201377927916474203960970319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8283841442846409436617835294959077501810113239188947994537642136672813293201377927916474203960970319 + (7714643438124967679642178847596019842839254992572575317179776269178834740877401084933859934767520 : Int) * 3) * (8283841442846409436617835294959077501810113239188947994537642136672813293201377927916474203960970319 : Int) = (2768995124386928113218920610500621853779543668055555240163060488493449932474670043723758594588424293 : Int) * 3 * 8283841442846409436617835294959077501810113239188947994537642136672813293201377927916474203960970319 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082P02LogY ^ 2) * q11EdgeS003G029082P02LogH2)) = N3.frac (2768995124386928113218920610500621853779543668055555240163060488493449932474670043723758594588424293) (8283841442846409436617835294959077501810113239188947994537642136672813293201377927916474203960970319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8283841442846409436617835294959077501810113239188947994537642136672813293201377927916474203960970319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8283841442846409436617835294959077501810113239188947994537642136672813293201377927916474203960970319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2768995124386928113218920610500621853779543668055555240163060488493449932474670043723758594588424293 : Int) * 8283841442846409436617835294959077501810113239188947994537642136672813293201377927916474203960970319 = (2768995124386928113218920610500621853779543668055555240163060488493449932474670043723758594588424293 : Int) * 8283841442846409436617835294959077501810113239188947994537642136672813293201377927916474203960970319 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082P02LogY ^ 2) * q11EdgeS003G029082P02LogH2)) = q11EdgeS003G029082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P02LogY ^ 2) 1 4 q11EdgeS003G029082P02LogH2 q11EdgeS003G029082P02LogH1 q11EdgeS003G029082P02LogH2_exact hBridge32
theorem q11EdgeS003G029082P02LogH0_exact : hsum (q11EdgeS003G029082P02LogY ^ 2) 0 6 = q11EdgeS003G029082P02LogH0 := by
  have hBridge1 : q11EdgeS003G029082P02LogY = N3.frac (-140253458285) (2058769797267) := rfl
  have hInt2 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140253458285 : Int) * (-140253458285 : Int) * (4238533078138804280669289 : Int) = (19671032560902235141225 : Int) * 2058769797267 * 2058769797267 := rfl
  have hBridge6 : (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) = N3.frac (19671032560902235141225) (4238533078138804280669289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P02LogY ^ 2) = (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) := pow_two q11EdgeS003G029082P02LogY
  have hBridge8 : (q11EdgeS003G029082P02LogY ^ 2) = N3.frac (19671032560902235141225) (4238533078138804280669289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P02LogH0 = N3.frac (35165804962814380320949391640581098242499968642391357220762128443478747637187091416494592658708449568401550893317744259612116) (35111335969561585523288780310316111436487666588058899453862638102497089170546788275401932229108086452074376618724999183833191) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P02LogH1 = N3.frac (2768995124386928113218920610500621853779543668055555240163060488493449932474670043723758594588424293) (8283841442846409436617835294959077501810113239188947994537642136672813293201377927916474203960970319) := rfl
  have hInt19 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8283841442846409436617835294959077501810113239188947994537642136672813293201377927916474203960970319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35111335969561585523288780310316111436487666588058899453862638102497089170546788275401932229108086452074376618724999183833191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19671032560902235141225 : Int) * (2768995124386928113218920610500621853779543668055555240163060488493449932474670043723758594588424293 : Int) * (35111335969561585523288780310316111436487666588058899453862638102497089170546788275401932229108086452074376618724999183833191 : Int) = (54468993252794797660611330264986806012302054332457766899490340981658466640303141092660429600363116327174274592745075778925 : Int) * 4238533078138804280669289 * 8283841442846409436617835294959077501810113239188947994537642136672813293201377927916474203960970319 := rfl
  have hBridge23 : ((q11EdgeS003G029082P02LogY ^ 2) * q11EdgeS003G029082P02LogH1) = N3.frac (54468993252794797660611330264986806012302054332457766899490340981658466640303141092660429600363116327174274592745075778925) (35111335969561585523288780310316111436487666588058899453862638102497089170546788275401932229108086452074376618724999183833191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35111335969561585523288780310316111436487666588058899453862638102497089170546788275401932229108086452074376618724999183833191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35111335969561585523288780310316111436487666588058899453862638102497089170546788275401932229108086452074376618724999183833191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35111335969561585523288780310316111436487666588058899453862638102497089170546788275401932229108086452074376618724999183833191 + (54468993252794797660611330264986806012302054332457766899490340981658466640303141092660429600363116327174274592745075778925 : Int) * 1) * (35111335969561585523288780310316111436487666588058899453862638102497089170546788275401932229108086452074376618724999183833191 : Int) = (35165804962814380320949391640581098242499968642391357220762128443478747637187091416494592658708449568401550893317744259612116 : Int) * 1 * 35111335969561585523288780310316111436487666588058899453862638102497089170546788275401932229108086452074376618724999183833191 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082P02LogY ^ 2) * q11EdgeS003G029082P02LogH1)) = N3.frac (35165804962814380320949391640581098242499968642391357220762128443478747637187091416494592658708449568401550893317744259612116) (35111335969561585523288780310316111436487666588058899453862638102497089170546788275401932229108086452074376618724999183833191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35111335969561585523288780310316111436487666588058899453862638102497089170546788275401932229108086452074376618724999183833191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35111335969561585523288780310316111436487666588058899453862638102497089170546788275401932229108086452074376618724999183833191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35165804962814380320949391640581098242499968642391357220762128443478747637187091416494592658708449568401550893317744259612116 : Int) * 35111335969561585523288780310316111436487666588058899453862638102497089170546788275401932229108086452074376618724999183833191 = (35165804962814380320949391640581098242499968642391357220762128443478747637187091416494592658708449568401550893317744259612116 : Int) * 35111335969561585523288780310316111436487666588058899453862638102497089170546788275401932229108086452074376618724999183833191 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082P02LogY ^ 2) * q11EdgeS003G029082P02LogH1)) = q11EdgeS003G029082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P02LogY ^ 2) 0 5 q11EdgeS003G029082P02LogH1 q11EdgeS003G029082P02LogH0 q11EdgeS003G029082P02LogH1_exact hBridge32
theorem q11EdgeS003G029082P02LogP0_exact : (q11EdgeS003G029082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G029082P02LogP0 := by
  have hBridge1 : q11EdgeS003G029082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G029082P02LogP1_exact : (q11EdgeS003G029082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G029082P02LogP1 := by
  have hBridge1 : q11EdgeS003G029082P02LogP1 = N3.frac (19671032560902235141225) (4238533078138804280669289) := rfl
  have hBridge2 : q11EdgeS003G029082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082P02LogY = N3.frac (-140253458285) (2058769797267) := rfl
  have hInt4 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140253458285 : Int) * (-140253458285 : Int) * (4238533078138804280669289 : Int) = (19671032560902235141225 : Int) * 2058769797267 * 2058769797267 := rfl
  have hBridge8 : (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) = N3.frac (19671032560902235141225) (4238533078138804280669289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P02LogY ^ 2) = (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) := pow_two q11EdgeS003G029082P02LogY
  have hBridge10 : (q11EdgeS003G029082P02LogY ^ 2) = N3.frac (19671032560902235141225) (4238533078138804280669289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19671032560902235141225 : Int) * (4238533078138804280669289 : Int) = (19671032560902235141225 : Int) * 1 * 4238533078138804280669289 := rfl
  have hBridge15 : (q11EdgeS003G029082P02LogP0 * (q11EdgeS003G029082P02LogY ^ 2)) = N3.frac (19671032560902235141225) (4238533078138804280669289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19671032560902235141225 : Int) * 4238533078138804280669289 = (19671032560902235141225 : Int) * 4238533078138804280669289 := rfl
  have hBridge19 : (q11EdgeS003G029082P02LogP0 * (q11EdgeS003G029082P02LogY ^ 2)) = q11EdgeS003G029082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P02LogY ^ 2) 0 q11EdgeS003G029082P02LogP0 q11EdgeS003G029082P02LogP1 q11EdgeS003G029082P02LogP0_exact hBridge19
theorem q11EdgeS003G029082P02LogP2_exact : (q11EdgeS003G029082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G029082P02LogP2 := by
  have hBridge1 : q11EdgeS003G029082P02LogP2 = N3.frac (386949522012075947280440374822061295694500625) (17965162654476807153988821438815202755961787765521) := rfl
  have hBridge2 : q11EdgeS003G029082P02LogP1 = N3.frac (19671032560902235141225) (4238533078138804280669289) := rfl
  have hBridge3 : q11EdgeS003G029082P02LogY = N3.frac (-140253458285) (2058769797267) := rfl
  have hInt4 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140253458285 : Int) * (-140253458285 : Int) * (4238533078138804280669289 : Int) = (19671032560902235141225 : Int) * 2058769797267 * 2058769797267 := rfl
  have hBridge8 : (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) = N3.frac (19671032560902235141225) (4238533078138804280669289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P02LogY ^ 2) = (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) := pow_two q11EdgeS003G029082P02LogY
  have hBridge10 : (q11EdgeS003G029082P02LogY ^ 2) = N3.frac (19671032560902235141225) (4238533078138804280669289) := hBridge9.trans hBridge8
  have hInt11 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17965162654476807153988821438815202755961787765521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19671032560902235141225 : Int) * (19671032560902235141225 : Int) * (17965162654476807153988821438815202755961787765521 : Int) = (386949522012075947280440374822061295694500625 : Int) * 4238533078138804280669289 * 4238533078138804280669289 := rfl
  have hBridge15 : (q11EdgeS003G029082P02LogP1 * (q11EdgeS003G029082P02LogY ^ 2)) = N3.frac (386949522012075947280440374822061295694500625) (17965162654476807153988821438815202755961787765521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17965162654476807153988821438815202755961787765521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17965162654476807153988821438815202755961787765521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (386949522012075947280440374822061295694500625 : Int) * 17965162654476807153988821438815202755961787765521 = (386949522012075947280440374822061295694500625 : Int) * 17965162654476807153988821438815202755961787765521 := rfl
  have hBridge19 : (q11EdgeS003G029082P02LogP1 * (q11EdgeS003G029082P02LogY ^ 2)) = q11EdgeS003G029082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P02LogY ^ 2) 1 q11EdgeS003G029082P02LogP1 q11EdgeS003G029082P02LogP2 q11EdgeS003G029082P02LogP1_exact hBridge19
theorem q11EdgeS003G029082P02LogP3_exact : (q11EdgeS003G029082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G029082P02LogP3 := by
  have hBridge1 : q11EdgeS003G029082P02LogP3 = N3.frac (7611696646925102128785897652713365730180084014681884255852725765625) (76145936165143873385370087052214185281570131731734946299278860201677784569) := rfl
  have hBridge2 : q11EdgeS003G029082P02LogP2 = N3.frac (386949522012075947280440374822061295694500625) (17965162654476807153988821438815202755961787765521) := rfl
  have hBridge3 : q11EdgeS003G029082P02LogY = N3.frac (-140253458285) (2058769797267) := rfl
  have hInt4 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140253458285 : Int) * (-140253458285 : Int) * (4238533078138804280669289 : Int) = (19671032560902235141225 : Int) * 2058769797267 * 2058769797267 := rfl
  have hBridge8 : (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) = N3.frac (19671032560902235141225) (4238533078138804280669289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P02LogY ^ 2) = (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) := pow_two q11EdgeS003G029082P02LogY
  have hBridge10 : (q11EdgeS003G029082P02LogY ^ 2) = N3.frac (19671032560902235141225) (4238533078138804280669289) := hBridge9.trans hBridge8
  have hInt11 : (17965162654476807153988821438815202755961787765521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76145936165143873385370087052214185281570131731734946299278860201677784569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (386949522012075947280440374822061295694500625 : Int) * (19671032560902235141225 : Int) * (76145936165143873385370087052214185281570131731734946299278860201677784569 : Int) = (7611696646925102128785897652713365730180084014681884255852725765625 : Int) * 17965162654476807153988821438815202755961787765521 * 4238533078138804280669289 := rfl
  have hBridge15 : (q11EdgeS003G029082P02LogP2 * (q11EdgeS003G029082P02LogY ^ 2)) = N3.frac (7611696646925102128785897652713365730180084014681884255852725765625) (76145936165143873385370087052214185281570131731734946299278860201677784569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76145936165143873385370087052214185281570131731734946299278860201677784569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (76145936165143873385370087052214185281570131731734946299278860201677784569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7611696646925102128785897652713365730180084014681884255852725765625 : Int) * 76145936165143873385370087052214185281570131731734946299278860201677784569 = (7611696646925102128785897652713365730180084014681884255852725765625 : Int) * 76145936165143873385370087052214185281570131731734946299278860201677784569 := rfl
  have hBridge19 : (q11EdgeS003G029082P02LogP2 * (q11EdgeS003G029082P02LogY ^ 2)) = q11EdgeS003G029082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P02LogY ^ 2) 2 q11EdgeS003G029082P02LogP2 q11EdgeS003G029082P02LogP3 q11EdgeS003G029082P02LogP2_exact hBridge19
theorem q11EdgeS003G029082P02LogP4_exact : (q11EdgeS003G029082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G029082P02LogP4 := by
  have hBridge1 : q11EdgeS003G029082P02LogP4 = N3.frac (149729932585374048055873034476514882132044846850356966584699213915388691813949868125390625) (322747069201808159868227349154249772797796619708660311475492550779460258176677062126615878076401441) := rfl
  have hBridge2 : q11EdgeS003G029082P02LogP3 = N3.frac (7611696646925102128785897652713365730180084014681884255852725765625) (76145936165143873385370087052214185281570131731734946299278860201677784569) := rfl
  have hBridge3 : q11EdgeS003G029082P02LogY = N3.frac (-140253458285) (2058769797267) := rfl
  have hInt4 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140253458285 : Int) * (-140253458285 : Int) * (4238533078138804280669289 : Int) = (19671032560902235141225 : Int) * 2058769797267 * 2058769797267 := rfl
  have hBridge8 : (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) = N3.frac (19671032560902235141225) (4238533078138804280669289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P02LogY ^ 2) = (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) := pow_two q11EdgeS003G029082P02LogY
  have hBridge10 : (q11EdgeS003G029082P02LogY ^ 2) = N3.frac (19671032560902235141225) (4238533078138804280669289) := hBridge9.trans hBridge8
  have hInt11 : (76145936165143873385370087052214185281570131731734946299278860201677784569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (322747069201808159868227349154249772797796619708660311475492550779460258176677062126615878076401441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7611696646925102128785897652713365730180084014681884255852725765625 : Int) * (19671032560902235141225 : Int) * (322747069201808159868227349154249772797796619708660311475492550779460258176677062126615878076401441 : Int) = (149729932585374048055873034476514882132044846850356966584699213915388691813949868125390625 : Int) * 76145936165143873385370087052214185281570131731734946299278860201677784569 * 4238533078138804280669289 := rfl
  have hBridge15 : (q11EdgeS003G029082P02LogP3 * (q11EdgeS003G029082P02LogY ^ 2)) = N3.frac (149729932585374048055873034476514882132044846850356966584699213915388691813949868125390625) (322747069201808159868227349154249772797796619708660311475492550779460258176677062126615878076401441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (322747069201808159868227349154249772797796619708660311475492550779460258176677062126615878076401441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (322747069201808159868227349154249772797796619708660311475492550779460258176677062126615878076401441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (149729932585374048055873034476514882132044846850356966584699213915388691813949868125390625 : Int) * 322747069201808159868227349154249772797796619708660311475492550779460258176677062126615878076401441 = (149729932585374048055873034476514882132044846850356966584699213915388691813949868125390625 : Int) * 322747069201808159868227349154249772797796619708660311475492550779460258176677062126615878076401441 := rfl
  have hBridge19 : (q11EdgeS003G029082P02LogP3 * (q11EdgeS003G029082P02LogY ^ 2)) = q11EdgeS003G029082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P02LogY ^ 2) 3 q11EdgeS003G029082P02LogP3 q11EdgeS003G029082P02LogP4 q11EdgeS003G029082P02LogP3_exact hBridge19
theorem q11EdgeS003G029082P02LogP5_exact : (q11EdgeS003G029082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G029082P02LogP5 := by
  have hBridge1 : q11EdgeS003G029082P02LogP5 = N3.frac (2945342379228589485957857844030667345695604100399805048806515548924224742919110519661792207786931936555166015625) (1367974128684217617790471960142186159863155841093203874825817068928458019631693049690984372562652718911988699430844124045449) := rfl
  have hBridge2 : q11EdgeS003G029082P02LogP4 = N3.frac (149729932585374048055873034476514882132044846850356966584699213915388691813949868125390625) (322747069201808159868227349154249772797796619708660311475492550779460258176677062126615878076401441) := rfl
  have hBridge3 : q11EdgeS003G029082P02LogY = N3.frac (-140253458285) (2058769797267) := rfl
  have hInt4 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140253458285 : Int) * (-140253458285 : Int) * (4238533078138804280669289 : Int) = (19671032560902235141225 : Int) * 2058769797267 * 2058769797267 := rfl
  have hBridge8 : (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) = N3.frac (19671032560902235141225) (4238533078138804280669289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P02LogY ^ 2) = (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) := pow_two q11EdgeS003G029082P02LogY
  have hBridge10 : (q11EdgeS003G029082P02LogY ^ 2) = N3.frac (19671032560902235141225) (4238533078138804280669289) := hBridge9.trans hBridge8
  have hInt11 : (322747069201808159868227349154249772797796619708660311475492550779460258176677062126615878076401441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1367974128684217617790471960142186159863155841093203874825817068928458019631693049690984372562652718911988699430844124045449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (149729932585374048055873034476514882132044846850356966584699213915388691813949868125390625 : Int) * (19671032560902235141225 : Int) * (1367974128684217617790471960142186159863155841093203874825817068928458019631693049690984372562652718911988699430844124045449 : Int) = (2945342379228589485957857844030667345695604100399805048806515548924224742919110519661792207786931936555166015625 : Int) * 322747069201808159868227349154249772797796619708660311475492550779460258176677062126615878076401441 * 4238533078138804280669289 := rfl
  have hBridge15 : (q11EdgeS003G029082P02LogP4 * (q11EdgeS003G029082P02LogY ^ 2)) = N3.frac (2945342379228589485957857844030667345695604100399805048806515548924224742919110519661792207786931936555166015625) (1367974128684217617790471960142186159863155841093203874825817068928458019631693049690984372562652718911988699430844124045449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1367974128684217617790471960142186159863155841093203874825817068928458019631693049690984372562652718911988699430844124045449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1367974128684217617790471960142186159863155841093203874825817068928458019631693049690984372562652718911988699430844124045449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2945342379228589485957857844030667345695604100399805048806515548924224742919110519661792207786931936555166015625 : Int) * 1367974128684217617790471960142186159863155841093203874825817068928458019631693049690984372562652718911988699430844124045449 = (2945342379228589485957857844030667345695604100399805048806515548924224742919110519661792207786931936555166015625 : Int) * 1367974128684217617790471960142186159863155841093203874825817068928458019631693049690984372562652718911988699430844124045449 := rfl
  have hBridge19 : (q11EdgeS003G029082P02LogP4 * (q11EdgeS003G029082P02LogY ^ 2)) = q11EdgeS003G029082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P02LogY ^ 2) 4 q11EdgeS003G029082P02LogP4 q11EdgeS003G029082P02LogP5 q11EdgeS003G029082P02LogP4_exact hBridge19
theorem q11EdgeS003G029082P02LogP6_exact : (q11EdgeS003G029082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G029082P02LogP6 := by
  have hBridge1 : q11EdgeS003G029082P02LogP6 = N3.frac (57937925844810842858629968379199397022014487283708743394111263690207112464703258786256897705789463898309772010052156700110742431640625) (5798203594466165654461486886707806598294874021219830182246385421498112323585925635429196699932516694394540278566538843609091494945751468659974515761) := rfl
  have hBridge2 : q11EdgeS003G029082P02LogP5 = N3.frac (2945342379228589485957857844030667345695604100399805048806515548924224742919110519661792207786931936555166015625) (1367974128684217617790471960142186159863155841093203874825817068928458019631693049690984372562652718911988699430844124045449) := rfl
  have hBridge3 : q11EdgeS003G029082P02LogY = N3.frac (-140253458285) (2058769797267) := rfl
  have hInt4 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140253458285 : Int) * (-140253458285 : Int) * (4238533078138804280669289 : Int) = (19671032560902235141225 : Int) * 2058769797267 * 2058769797267 := rfl
  have hBridge8 : (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) = N3.frac (19671032560902235141225) (4238533078138804280669289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P02LogY ^ 2) = (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) := pow_two q11EdgeS003G029082P02LogY
  have hBridge10 : (q11EdgeS003G029082P02LogY ^ 2) = N3.frac (19671032560902235141225) (4238533078138804280669289) := hBridge9.trans hBridge8
  have hInt11 : (1367974128684217617790471960142186159863155841093203874825817068928458019631693049690984372562652718911988699430844124045449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5798203594466165654461486886707806598294874021219830182246385421498112323585925635429196699932516694394540278566538843609091494945751468659974515761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2945342379228589485957857844030667345695604100399805048806515548924224742919110519661792207786931936555166015625 : Int) * (19671032560902235141225 : Int) * (5798203594466165654461486886707806598294874021219830182246385421498112323585925635429196699932516694394540278566538843609091494945751468659974515761 : Int) = (57937925844810842858629968379199397022014487283708743394111263690207112464703258786256897705789463898309772010052156700110742431640625 : Int) * 1367974128684217617790471960142186159863155841093203874825817068928458019631693049690984372562652718911988699430844124045449 * 4238533078138804280669289 := rfl
  have hBridge15 : (q11EdgeS003G029082P02LogP5 * (q11EdgeS003G029082P02LogY ^ 2)) = N3.frac (57937925844810842858629968379199397022014487283708743394111263690207112464703258786256897705789463898309772010052156700110742431640625) (5798203594466165654461486886707806598294874021219830182246385421498112323585925635429196699932516694394540278566538843609091494945751468659974515761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5798203594466165654461486886707806598294874021219830182246385421498112323585925635429196699932516694394540278566538843609091494945751468659974515761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5798203594466165654461486886707806598294874021219830182246385421498112323585925635429196699932516694394540278566538843609091494945751468659974515761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57937925844810842858629968379199397022014487283708743394111263690207112464703258786256897705789463898309772010052156700110742431640625 : Int) * 5798203594466165654461486886707806598294874021219830182246385421498112323585925635429196699932516694394540278566538843609091494945751468659974515761 = (57937925844810842858629968379199397022014487283708743394111263690207112464703258786256897705789463898309772010052156700110742431640625 : Int) * 5798203594466165654461486886707806598294874021219830182246385421498112323585925635429196699932516694394540278566538843609091494945751468659974515761 := rfl
  have hBridge19 : (q11EdgeS003G029082P02LogP5 * (q11EdgeS003G029082P02LogY ^ 2)) = q11EdgeS003G029082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P02LogY ^ 2) 5 q11EdgeS003G029082P02LogP5 q11EdgeS003G029082P02LogP6 q11EdgeS003G029082P02LogP5_exact hBridge19
def q11EdgeS003G029082P02LogPositive : QI := ⟨((1374206159599 : Rat) / 1099511627776), ((1374206159601 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G029082P02LogPositive_exact : logPos q11EdgeS003G029082P02LogArgument q11EdgeS003G029082P02LogK = q11EdgeS003G029082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G029082P02LogArgument q11EdgeS003G029082P02LogK q11EdgeS003G029082P02LogDown q11EdgeS003G029082P02LogUp q11EdgeS003G029082P02LogY q11EdgeS003G029082P02LogH0 q11EdgeS003G029082P02LogP6 q11EdgeS003G029082P02LogPositive
    q11EdgeS003G029082P02LogDown_exact q11EdgeS003G029082P02LogUp_exact q11EdgeS003G029082P02LogY_exact q11EdgeS003G029082P02LogH0_exact q11EdgeS003G029082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P02LogDown = N3.frac (959258169491) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G029082P02LogUp = N3.frac (239814542373) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G029082P02LogY = N3.frac (-140253458285) (2058769797267) := rfl
  have hBridge7 : q11EdgeS003G029082P02LogH0 = N3.frac (35165804962814380320949391640581098242499968642391357220762128443478747637187091416494592658708449568401550893317744259612116) (35111335969561585523288780310316111436487666588058899453862638102497089170546788275401932229108086452074376618724999183833191) := rfl
  have hBridge8 : q11EdgeS003G029082P02LogP6 = N3.frac (57937925844810842858629968379199397022014487283708743394111263690207112464703258786256897705789463898309772010052156700110742431640625) (5798203594466165654461486886707806598294874021219830182246385421498112323585925635429196699932516694394540278566538843609091494945751468659974515761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (959258169491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959258169490 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G029082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2058769797267 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2058769797266 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140253458285 : Int) * 1 < (0 : Int) * 2058769797267 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140253458284 rfl
  have hBridge16 : q11EdgeS003G029082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G029082P02LogY) = N3.frac (140253458285) (2058769797267) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140253458285) (2058769797267))
  have hInt18 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35111335969561585523288780310316111436487666588058899453862638102497089170546788275401932229108086452074376618724999183833191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72286158035827830310652324346565202090781493488043910031683920466343721838104232485287208578260928541167473662937871525724999099015688997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140253458285 : Int) * (35165804962814380320949391640581098242499968642391357220762128443478747637187091416494592658708449568401550893317744259612116 : Int) * (72286158035827830310652324346565202090781493488043910031683920466343721838104232485287208578260928541167473662937871525724999099015688997 : Int) = (-4932125759410532666542400412058368775513956166099444302606694717555258512016262040723805912386232773518833172345244729765806121686581060 : Int) * 2058769797267 * 35111335969561585523288780310316111436487666588058899453862638102497089170546788275401932229108086452074376618724999183833191 := rfl
  have hBridge22 : (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogH0) = N3.frac (-4932125759410532666542400412058368775513956166099444302606694717555258512016262040723805912386232773518833172345244729765806121686581060) (72286158035827830310652324346565202090781493488043910031683920466343721838104232485287208578260928541167473662937871525724999099015688997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (72286158035827830310652324346565202090781493488043910031683920466343721838104232485287208578260928541167473662937871525724999099015688997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72286158035827830310652324346565202090781493488043910031683920466343721838104232485287208578260928541167473662937871525724999099015688997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4932125759410532666542400412058368775513956166099444302606694717555258512016262040723805912386232773518833172345244729765806121686581060 : Int) * (72286158035827830310652324346565202090781493488043910031683920466343721838104232485287208578260928541167473662937871525724999099015688997 : Int) = (-9864251518821065333084800824116737551027912332198888605213389435110517024032524081447611824772465547037666344690489459531612243373162120 : Int) * 1 * 72286158035827830310652324346565202090781493488043910031683920466343721838104232485287208578260928541167473662937871525724999099015688997 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogH0)) = N3.frac (-9864251518821065333084800824116737551027912332198888605213389435110517024032524081447611824772465547037666344690489459531612243373162120) (72286158035827830310652324346565202090781493488043910031683920466343721838104232485287208578260928541167473662937871525724999099015688997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5798203594466165654461486886707806598294874021219830182246385421498112323585925635429196699932516694394540278566538843609091494945751468659974515761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11937166438691898547526513731806809987437782696552054840343558576861213051852190422907105442452732827499740684616098880426969915647518706296063237970660466225187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140253458285 : Int) * (57937925844810842858629968379199397022014487283708743394111263690207112464703258786256897705789463898309772010052156700110742431640625 : Int) * (11937166438691898547526513731806809987437782696552054840343558576861213051852190422907105442452732827499740684616098880426969915647518706296063237970660466225187 : Int) = (8125994465594600932588548422322911691924262118911307201715753436623098411078562041081841533672454777854103090619710760413265268516487862548828125 : Int) * 2058769797267 * 5798203594466165654461486886707806598294874021219830182246385421498112323585925635429196699932516694394540278566538843609091494945751468659974515761 := rfl
  have hBridge32 : ((-q11EdgeS003G029082P02LogY) * q11EdgeS003G029082P02LogP6) = N3.frac (8125994465594600932588548422322911691924262118911307201715753436623098411078562041081841533672454777854103090619710760413265268516487862548828125) (11937166438691898547526513731806809987437782696552054840343558576861213051852190422907105442452732827499740684616098880426969915647518706296063237970660466225187) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2058769797267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140253458285 : Int) * (-140253458285 : Int) * (4238533078138804280669289 : Int) = (19671032560902235141225 : Int) * 2058769797267 * 2058769797267 := rfl
  have hBridge37 : (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) = N3.frac (19671032560902235141225) (4238533078138804280669289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G029082P02LogY ^ 2) = (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogY) := pow_two q11EdgeS003G029082P02LogY
  have hBridge39 : (q11EdgeS003G029082P02LogY ^ 2) = N3.frac (19671032560902235141225) (4238533078138804280669289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4238533078138804280669289 - (19671032560902235141225 : Int) * 1) * (4238533078138804280669289 : Int) = (4218862045577902045528064 : Int) * 1 * 4238533078138804280669289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G029082P02LogY ^ 2)) = N3.frac (4218862045577902045528064) (4238533078138804280669289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11937166438691898547526513731806809987437782696552054840343558576861213051852190422907105442452732827499740684616098880426969915647518706296063237970660466225187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4238533078138804280669289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (11881766047714289690048628098891832784192220075959816400175087145193485703567692577389291605192585475387710868181144339977633920058669809556059309649594272448512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4218862045577902045528064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8125994465594600932588548422322911691924262118911307201715753436623098411078562041081841533672454777854103090619710760413265268516487862548828125 : Int) * 4238533078138804280669289 * (11881766047714289690048628098891832784192220075959816400175087145193485703567692577389291605192585475387710868181144339977633920058669809556059309649594272448512 : Int) = (8125994465594600932588548422322911691924262118911307201715753436623098411078562041081841533672454777854103090619710760413265268516487862548828125 : Int) * 11937166438691898547526513731806809987437782696552054840343558576861213051852190422907105442452732827499740684616098880426969915647518706296063237970660466225187 * (4218862045577902045528064 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G029082P02LogY) * q11EdgeS003G029082P02LogP6) / ((1 : Rat) - (q11EdgeS003G029082P02LogY ^ 2))) = N3.frac (8125994465594600932588548422322911691924262118911307201715753436623098411078562041081841533672454777854103090619710760413265268516487862548828125) (11881766047714289690048628098891832784192220075959816400175087145193485703567692577389291605192585475387710868181144339977633920058669809556059309649594272448512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11881766047714289690048628098891832784192220075959816400175087145193485703567692577389291605192585475387710868181144339977633920058669809556059309649594272448512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5940883023857144845024314049445916392096110037979908200087543572596742851783846288694645802596292737693855434090572169988816960029334904778029654824797136224256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8125994465594600932588548422322911691924262118911307201715753436623098411078562041081841533672454777854103090619710760413265268516487862548828125 : Int) * (5940883023857144845024314049445916392096110037979908200087543572596742851783846288694645802596292737693855434090572169988816960029334904778029654824797136224256 : Int) = (8125994465594600932588548422322911691924262118911307201715753436623098411078562041081841533672454777854103090619710760413265268516487862548828125 : Int) * 1 * 11881766047714289690048628098891832784192220075959816400175087145193485703567692577389291605192585475387710868181144339977633920058669809556059309649594272448512 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G029082P02LogY) * q11EdgeS003G029082P02LogP6) / ((1 : Rat) - (q11EdgeS003G029082P02LogY ^ 2)))) = N3.frac (8125994465594600932588548422322911691924262118911307201715753436623098411078562041081841533672454777854103090619710760413265268516487862548828125) (5940883023857144845024314049445916392096110037979908200087543572596742851783846288694645802596292737693855434090572169988816960029334904778029654824797136224256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G029082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G029082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G029082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G029082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((239814542373 : Int) * 1099511627776 - (959258169491 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G029082P02LogUp - q11EdgeS003G029082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (959258169491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (959258169491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (959258169491 : Int) = (1 : Int) * 1099511627776 * (959258169491 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G029082P02LogUp - q11EdgeS003G029082P02LogDown) / q11EdgeS003G029082P02LogDown) = N3.frac (1) (959258169491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (72286158035827830310652324346565202090781493488043910031683920466343721838104232485287208578260928541167473662937871525724999099015688997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5940883023857144845024314049445916392096110037979908200087543572596742851783846288694645802596292737693855434090572169988816960029334904778029654824797136224256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (457447992837000153066872181807335562191400472924452931406740855089949199587356164229487726799914540802426868424974057089138905922258787667908283421509379489267712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9864251518821065333084800824116737551027912332198888605213389435110517024032524081447611824772465547037666344690489459531612243373162120 : Int) * 5940883023857144845024314049445916392096110037979908200087543572596742851783846288694645802596292737693855434090572169988816960029334904778029654824797136224256 - (8125994465594600932588548422322911691924262118911307201715753436623098411078562041081841533672454777854103090619710760413265268516487862548828125 : Int) * 72286158035827830310652324346565202090781493488043910031683920466343721838104232485287208578260928541167473662937871525724999099015688997) * (457447992837000153066872181807335562191400472924452931406740855089949199587356164229487726799914540802426868424974057089138905922258787667908283421509379489267712 : Int) = (-62423874511183175917393982867802605771202644292832816890266483745247592085073121819516245136854330133670763654443422124756511761600409606301012931989127582369145 : Int) * 72286158035827830310652324346565202090781493488043910031683920466343721838104232485287208578260928541167473662937871525724999099015688997 * 5940883023857144845024314049445916392096110037979908200087543572596742851783846288694645802596292737693855434090572169988816960029334904778029654824797136224256 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P02LogY) * q11EdgeS003G029082P02LogP6) / ((1 : Rat) - (q11EdgeS003G029082P02LogY ^ 2))))) = N3.frac (-62423874511183175917393982867802605771202644292832816890266483745247592085073121819516245136854330133670763654443422124756511761600409606301012931989127582369145) (457447992837000153066872181807335562191400472924452931406740855089949199587356164229487726799914540802426868424974057089138905922258787667908283421509379489267712) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G029082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (457447992837000153066872181807335562191400472924452931406740855089949199587356164229487726799914540802426868424974057089138905922258787667908283421509379489267712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (218128200930118633778987971213977604957294689619280305579538753075575446885755617251151908302266378785336908543097523254937603913430589517549649916414918656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62423874511183175917393982867802605771202644292832816890266483745247592085073121819516245136854330133670763654443422124756511761600409606301012931989127582369145 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 457447992837000153066872181807335562191400472924452931406740855089949199587356164229487726799914540802426868424974057089138905922258787667908283421509379489267712) * (218128200930118633778987971213977604957294689619280305579538753075575446885755617251151908302266378785336908543097523254937603913430589517549649916414918656000000000000000000000 : Int) = (272623872024708867731545890008360624976712155879445913687158148160708735635350505744249157150275035581344461418678743826726752504801254392443606657523747965798934239518968988979 : Int) * 457447992837000153066872181807335562191400472924452931406740855089949199587356164229487726799914540802426868424974057089138905922258787667908283421509379489267712 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P02LogY) * q11EdgeS003G029082P02LogP6) / ((1 : Rat) - (q11EdgeS003G029082P02LogY ^ 2))))) + ((q11EdgeS003G029082P02LogK : Rat) * L2.lo)) = N3.frac (272623872024708867731545890008360624976712155879445913687158148160708735635350505744249157150275035581344461418678743826726752504801254392443606657523747965798934239518968988979) (218128200930118633778987971213977604957294689619280305579538753075575446885755617251151908302266378785336908543097523254937603913430589517549649916414918656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (72286158035827830310652324346565202090781493488043910031683920466343721838104232485287208578260928541167473662937871525724999099015688997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5940883023857144845024314049445916392096110037979908200087543572596742851783846288694645802596292737693855434090572169988816960029334904778029654824797136224256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (457447992837000153066872181807335562191400472924452931406740855089949199587356164229487726799914540802426868424974057089138905922258787667908283421509379489267712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9864251518821065333084800824116737551027912332198888605213389435110517024032524081447611824772465547037666344690489459531612243373162120 : Int) * 5940883023857144845024314049445916392096110037979908200087543572596742851783846288694645802596292737693855434090572169988816960029334904778029654824797136224256 + (8125994465594600932588548422322911691924262118911307201715753436623098411078562041081841533672454777854103090619710760413265268516487862548828125 : Int) * 72286158035827830310652324346565202090781493488043910031683920466343721838104232485287208578260928541167473662937871525724999099015688997) * (457447992837000153066872181807335562191400472924452931406740855089949199587356164229487726799914540802426868424974057089138905922258787667908283421509379489267712 : Int) = (-62423874511181924514246281299258987134745606564432260553900171403938527859043881862360939038300003530074578096407632592880556326143305963449661392858295062837895 : Int) * 72286158035827830310652324346565202090781493488043910031683920466343721838104232485287208578260928541167473662937871525724999099015688997 * 5940883023857144845024314049445916392096110037979908200087543572596742851783846288694645802596292737693855434090572169988816960029334904778029654824797136224256 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P02LogY) * q11EdgeS003G029082P02LogP6) / ((1 : Rat) - (q11EdgeS003G029082P02LogY ^ 2))))) = N3.frac (-62423874511181924514246281299258987134745606564432260553900171403938527859043881862360939038300003530074578096407632592880556326143305963449661392858295062837895) (457447992837000153066872181807335562191400472924452931406740855089949199587356164229487726799914540802426868424974057089138905922258787667908283421509379489267712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (457447992837000153066872181807335562191400472924452931406740855089949199587356164229487726799914540802426868424974057089138905922258787667908283421509379489267712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (959258169491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (457447992837000153066872181807335562191400472924452931406740855089949199587356164229487726799914540802426868424974057089138905922258787667908283421509379489267712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62423874511181924514246281299258987134745606564432260553900171403938527859043881862360939038300003530074578096407632592880556326143305963449661392858295062837895 : Int) * 959258169491 + (1 : Int) * 457447992837000153066872181807335562191400472924452931406740855089949199587356164229487726799914540802426868424974057089138905922258787667908283421509379489267712) * (457447992837000153066872181807335562191400472924452931406740855089949199587356164229487726799914540802426868424974057089138905922258787667908283421509379489267712 : Int) = (-62423874510705047686520403855463701241377467639000139203326318382859924960286232422632946177888883870026048671042270996913181756441666036942292151207573206153863 : Int) * 457447992837000153066872181807335562191400472924452931406740855089949199587356164229487726799914540802426868424974057089138905922258787667908283421509379489267712 * 959258169491 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P02LogY) * q11EdgeS003G029082P02LogP6) / ((1 : Rat) - (q11EdgeS003G029082P02LogY ^ 2))))) + ((q11EdgeS003G029082P02LogUp - q11EdgeS003G029082P02LogDown) / q11EdgeS003G029082P02LogDown)) = N3.frac (-62423874510705047686520403855463701241377467639000139203326318382859924960286232422632946177888883870026048671042270996913181756441666036942292151207573206153863) (457447992837000153066872181807335562191400472924452931406740855089949199587356164229487726799914540802426868424974057089138905922258787667908283421509379489267712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G029082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (457447992837000153066872181807335562191400472924452931406740855089949199587356164229487726799914540802426868424974057089138905922258787667908283421509379489267712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (218128200930118633778987971213977604957294689619280305579538753075575446885755617251151908302266378785336908543097523254937603913430589517549649916414918656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62423874510705047686520403855463701241377467639000139203326318382859924960286232422632946177888883870026048671042270996913181756441666036942292151207573206153863 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 457447992837000153066872181807335562191400472924452931406740855089949199587356164229487726799914540802426868424974057089138905922258787667908283421509379489267712) * (218128200930118633778987971213977604957294689619280305579538753075575446885755617251151908302266378785336908543097523254937603913430589517549649916414918656000000000000000000000 : Int) = (272623872024936857038848591480649188149986635276956131740653062362557992621777989830792811286045908933444686121991131393030093293646646468715139952500016711007244637069083982541 : Int) * 457447992837000153066872181807335562191400472924452931406740855089949199587356164229487726799914540802426868424974057089138905922258787667908283421509379489267712 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P02LogY) * q11EdgeS003G029082P02LogP6) / ((1 : Rat) - (q11EdgeS003G029082P02LogY ^ 2))))) + ((q11EdgeS003G029082P02LogUp - q11EdgeS003G029082P02LogDown) / q11EdgeS003G029082P02LogDown)) + ((q11EdgeS003G029082P02LogK : Rat) * L2.hi)) = N3.frac (272623872024936857038848591480649188149986635276956131740653062362557992621777989830792811286045908933444686121991131393030093293646646468715139952500016711007244637069083982541) (218128200930118633778987971213977604957294689619280305579538753075575446885755617251151908302266378785336908543097523254937603913430589517549649916414918656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (218128200930118633778987971213977604957294689619280305579538753075575446885755617251151908302266378785336908543097523254937603913430589517549649916414918656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1374206159599 : Int) * 218128200930118633778987971213977604957294689619280305579538753075575446885755617251151908302266378785336908543097523254937603913430589517549649916414918656000000000000000000000 ≤ (272623872024708867731545890008360624976712155879445913687158148160708735635350505744249157150275035581344461418678743826726752504801254392443606657523747965798934239518968988979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66208555122125645158718639813584781387945222365731613942957692394660859217012162197249359645887730652354264238844052273868794239849245854749966760216383075482260301565294280704 rfl
  have hInt115 : (272623872024708867731545890008360624976712155879445913687158148160708735635350505744249157150275035581344461418678743826726752504801254392443606657523747965798934239518968988979 : Int) * 1099511627776 < ((1374206159599 : Int)+1) * 218128200930118633778987971213977604957294689619280305579538753075575446885755617251151908302266378785336908543097523254937603913430589517549649916414918656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151919645807992988620269331400392823569349467253548691636581060680914587668743455053902548656378648132982644304253470981068809673581343662799683156198535580517739698434705719295 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P02LogY) * q11EdgeS003G029082P02LogP6) / ((1 : Rat) - (q11EdgeS003G029082P02LogY ^ 2))))) + ((q11EdgeS003G029082P02LogK : Rat) * L2.lo))) = N3.frac (1374206159599) 1099511627776 := root129_rdn_cert (1374206159599 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (218128200930118633778987971213977604957294689619280305579538753075575446885755617251151908302266378785336908543097523254937603913430589517549649916414918656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1374206159601 : Int)-1) * 218128200930118633778987971213977604957294689619280305579538753075575446885755617251151908302266378785336908543097523254937603913430589517549649916414918656000000000000000000000 < (272623872024936857038848591480649188149986635276956131740653062362557992621777989830792811286045908933444686121991131393030093293646646468715139952500016711007244637069083982541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98757248579922991137920519234837958826086146337346668176155317842108779311206161450684919280481003701387267746915886749184135704664574467938328178623829832474879408903674658815 rfl
  have hInt119 : (272623872024936857038848591480649188149986635276956131740653062362557992621777989830792811286045908933444686121991131393030093293646646468715139952500016711007244637069083982541 : Int) * 1099511627776 ≤ (1374206159601 : Int) * 218128200930118633778987971213977604957294689619280305579538753075575446885755617251151908302266378785336908543097523254937603913430589517549649916414918656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119370952350195642641067451979139646131208543281933637403383435233466667574549455800466989021785375083949640796181636505753468208766015049611321737791088823525120591096325341184 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P02LogY) * q11EdgeS003G029082P02LogP6) / ((1 : Rat) - (q11EdgeS003G029082P02LogY ^ 2))))) + ((q11EdgeS003G029082P02LogUp - q11EdgeS003G029082P02LogDown) / q11EdgeS003G029082P02LogDown)) + ((q11EdgeS003G029082P02LogK : Rat) * L2.hi))) = N3.frac (1374206159601) 1099511627776 := root129_rup_cert (1374206159601 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G029082P02LogPositive.lo = N3.frac (1374206159599) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G029082P02LogPositive.hi = N3.frac (1374206159601) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1374206159599 : Int) * 1099511627776 = (1374206159599 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G029082P02LogY) * q11EdgeS003G029082P02LogP6) / ((1 : Rat) - (q11EdgeS003G029082P02LogY ^ 2))))) + ((q11EdgeS003G029082P02LogK : Rat) * L2.lo))) = q11EdgeS003G029082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1374206159601 : Int) * 1099511627776 = (1374206159601 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G029082P02LogY * q11EdgeS003G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G029082P02LogY) * q11EdgeS003G029082P02LogP6) / ((1 : Rat) - (q11EdgeS003G029082P02LogY ^ 2))))) + ((q11EdgeS003G029082P02LogUp - q11EdgeS003G029082P02LogDown) / q11EdgeS003G029082P02LogDown)) + ((q11EdgeS003G029082P02LogK : Rat) * L2.hi))) = q11EdgeS003G029082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G029082P02LogValue : QI := ⟨((1374206159599 : Rat) / 1099511627776), ((1374206159601 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G029082P02LogValue_exact : logI q11EdgeS003G029082P02LogArgument = q11EdgeS003G029082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G029082P02LogArgument q11EdgeS003G029082P02LogK q11EdgeS003G029082P02LogPositive q11EdgeS003G029082P02LogValue q11EdgeS003G029082P02LogK_exact q11EdgeS003G029082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P02LogArgument = N3.frac (93186148441256726473182708202283157225324041) (26702731604872760189284668915924876025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26702731604872760189284668915924876025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26702731604872760189284668915924876024999999 rfl
  have hInt7 : (0 : Int) * 26702731604872760189284668915924876025000000 < (93186148441256726473182708202283157225324041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93186148441256726473182708202283157225324040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G029082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082P02LogPositive.lo = N3.frac (1374206159599) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G029082P02LogPositive.hi = N3.frac (1374206159601) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G029082P02LogValue.lo = N3.frac (1374206159599) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G029082P02LogValue.hi = N3.frac (1374206159601) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1374206159599 : Int) * 1099511627776 = (1374206159599 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G029082P02LogPositive.lo = q11EdgeS003G029082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1374206159601 : Int) * 1099511627776 = (1374206159601 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G029082P02LogPositive.hi = q11EdgeS003G029082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G029082P02AtanMagnitude : Rat := ((9423111924277049330429 : Rat) / 2095497579050000000000)
def q11EdgeS003G029082P02AtanReduced : Rat := ((2095497579050000000000 : Rat) / 9423111924277049330429)
def q11EdgeS003G029082P02AtanRatio : Rat := ((-1041121608077049330429 : Rat) / 39787945276158197321716)
def q11EdgeS003G029082P02AtanDown : Rat := ((-7192664173 : Rat) / 274877906944)
def q11EdgeS003G029082P02AtanUp : Rat := ((-28770656691 : Rat) / 1099511627776)
def q11EdgeS003G029082P02AtanIndex : Nat := 1
theorem q11EdgeS003G029082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G029082P02AtanArgument = q11EdgeS003G029082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G029082P02AtanArgument = N3.frac (9423111924277049330429) (2095497579050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (0 : Int) * 2095497579050000000000 ≤ (9423111924277049330429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9423111924277049330429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G029082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G029082P02AtanMagnitude = N3.frac (9423111924277049330429) (2095497579050000000000) := rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9423111924277049330429 : Int) * 2095497579050000000000 = (9423111924277049330429 : Int) * 2095497579050000000000 := rfl
  have hBridge11 : q11EdgeS003G029082P02AtanArgument = q11EdgeS003G029082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G029082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G029082P02AtanMagnitude = q11EdgeS003G029082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G029082P02AtanMagnitude = N3.frac (9423111924277049330429) (2095497579050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (1 : Int) * 2095497579050000000000 < (9423111924277049330429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7327614345227049330428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G029082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9423111924277049330429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9423111924277049330429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2095497579050000000000 * (9423111924277049330429 : Int) = (2095497579050000000000 : Int) * 1 * (9423111924277049330429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G029082P02AtanMagnitude) = N3.frac (2095497579050000000000) (9423111924277049330429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G029082P02AtanReduced = N3.frac (2095497579050000000000) (9423111924277049330429) := rfl
  have hInt14 : (9423111924277049330429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9423111924277049330429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2095497579050000000000 : Int) * 9423111924277049330429 = (2095497579050000000000 : Int) * 9423111924277049330429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G029082P02AtanMagnitude) = q11EdgeS003G029082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G029082P02AtanIndex_exact : atIdx q11EdgeS003G029082P02AtanReduced = q11EdgeS003G029082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G029082P02AtanReduced = N3.frac (2095497579050000000000) (9423111924277049330429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9423111924277049330429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9423111924277049330428 rfl
  have hInt12 : (1 : Int) * 9423111924277049330429 ≤ (2095497579050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7340868708122950669571 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G029082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9423111924277049330429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9423111924277049330428 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2095497579050000000000 : Int) * 8 < (3 : Int) * 9423111924277049330429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11505355140431147991286 rfl
  have hBridge25 : q11EdgeS003G029082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G029082P02AtanIndex]
theorem q11EdgeS003G029082P02AtanRatio_exact : (q11EdgeS003G029082P02AtanReduced - (q11EdgeS003G029082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G029082P02AtanReduced * ((q11EdgeS003G029082P02AtanIndex : Rat) / 4)) = q11EdgeS003G029082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G029082P02AtanReduced = N3.frac (2095497579050000000000) (9423111924277049330429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G029082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G029082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G029082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G029082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9423111924277049330429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37692447697108197321716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2095497579050000000000 : Int) * 4 - (1 : Int) * 9423111924277049330429) * (37692447697108197321716 : Int) = (-1041121608077049330429 : Int) * 9423111924277049330429 * 4 := rfl
  have hBridge16 : (q11EdgeS003G029082P02AtanReduced - ((q11EdgeS003G029082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1041121608077049330429) (37692447697108197321716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9423111924277049330429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9423111924277049330429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2095497579050000000000 : Int) * (1 : Int) * (9423111924277049330429 : Int) = (523874394762500000000 : Int) * 9423111924277049330429 * 4 := rfl
  have hBridge22 : (q11EdgeS003G029082P02AtanReduced * ((q11EdgeS003G029082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (523874394762500000000) (9423111924277049330429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9423111924277049330429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9423111924277049330429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9423111924277049330429 + (523874394762500000000 : Int) * 1) * (9423111924277049330429 : Int) = (9946986319039549330429 : Int) * 1 * 9423111924277049330429 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G029082P02AtanReduced * ((q11EdgeS003G029082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9946986319039549330429) (9423111924277049330429) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37692447697108197321716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9423111924277049330429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39787945276158197321716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9946986319039549330429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1041121608077049330429 : Int) * 9423111924277049330429 * (39787945276158197321716 : Int) = (-1041121608077049330429 : Int) * 37692447697108197321716 * (9946986319039549330429 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082P02AtanReduced - ((q11EdgeS003G029082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082P02AtanReduced * ((q11EdgeS003G029082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1041121608077049330429) (39787945276158197321716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G029082P02AtanRatio = N3.frac (-1041121608077049330429) (39787945276158197321716) := rfl
  have hInt35 : (39787945276158197321716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (39787945276158197321716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1041121608077049330429 : Int) * 39787945276158197321716 = (-1041121608077049330429 : Int) * 39787945276158197321716 := rfl
  have hBridge38 : ((q11EdgeS003G029082P02AtanReduced - ((q11EdgeS003G029082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082P02AtanReduced * ((q11EdgeS003G029082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G029082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G029082P02AtanDown_exact : rdn q11EdgeS003G029082P02AtanRatio = q11EdgeS003G029082P02AtanDown := by
  have hBridge1 : q11EdgeS003G029082P02AtanRatio = N3.frac (-1041121608077049330429) (39787945276158197321716) := rfl
  have hInt2 : 0 < (39787945276158197321716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-28770656692 : Int) * 39787945276158197321716 ≤ (-1041121608077049330429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10867409297644233927568 rfl
  have hInt4 : (-1041121608077049330429 : Int) * 1099511627776 < ((-28770656692 : Int)+1) * 39787945276158197321716 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28920535978513963394147 rfl
  have hBridge5 : (rdn q11EdgeS003G029082P02AtanRatio) = N3.frac (-28770656692) 1099511627776 := root129_rdn_cert (-28770656692 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082P02AtanDown = N3.frac (-7192664173) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-28770656692 : Int) * 274877906944 = (-7192664173 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G029082P02AtanRatio) = q11EdgeS003G029082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G029082P02AtanUp_exact : rup q11EdgeS003G029082P02AtanRatio = q11EdgeS003G029082P02AtanUp := by
  have hBridge1 : q11EdgeS003G029082P02AtanRatio = N3.frac (-1041121608077049330429) (39787945276158197321716) := rfl
  have hInt2 : 0 < (39787945276158197321716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-28770656691 : Int)-1) * 39787945276158197321716 < (-1041121608077049330429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10867409297644233927567 rfl
  have hInt4 : (-1041121608077049330429 : Int) * 1099511627776 ≤ (-28770656691 : Int) * 39787945276158197321716 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28920535978513963394148 rfl
  have hBridge5 : (rup q11EdgeS003G029082P02AtanRatio) = N3.frac (-28770656691) 1099511627776 := root129_rup_cert (-28770656691 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082P02AtanUp = N3.frac (-28770656691) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-28770656691 : Int) * 1099511627776 = (-28770656691 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G029082P02AtanRatio) = q11EdgeS003G029082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G029082P02AtanH0 : Rat := ((8531050254185221198397760502678538891706005223995317944471167787157738554515022117764704470188941398757106907647971693 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G029082P02AtanH1 : Rat := ((37628967334898199710680985212968151210669036277092496287971634903323201324458299276924366994843 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G029082P02AtanH2 : Rat := ((298785767558478314503241836570451206271836787556111808487520083065322653 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G029082P02AtanH3 : Rat := ((564889266386360194606757026132557043486070865199 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G029082P02AtanH4 : Rat := ((830670891223907537645135 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G029082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082P02AtanP1 : Rat := ((51734417905557773929 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G029082P02AtanP2 : Rat := ((2676449996026896808104110709245872097041 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G029082P02AtanP3 : Rat := ((138464582597783923120824610802845683335844854625703027844089 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G029082P02AtanP4 : Rat := ((7163384581232375939886043188975532429809291256625016808008963712241338920955681 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G029082P02AtanP5 : Rat := ((370593531543704705952943718405334389665412525530342864528097962579767790310458239844030375626240649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G029082P02AtanP6 : Rat := ((19172440633978526439835849201981372603149377697090733651202292759145710693264668328450901894390288989272814427292239921 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G029082P02AtanH6_exact : hsum (-q11EdgeS003G029082P02AtanDown ^ 2) 6 0 = q11EdgeS003G029082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G029082P02AtanDown = N3.frac (-7192664173) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7192664173 : Int) * (-7192664173 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51734417905557773929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P02AtanDown ^ 2) = (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) := pow_two q11EdgeS003G029082P02AtanDown
  have hBridge8 : (q11EdgeS003G029082P02AtanDown ^ 2) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P02AtanDown ^ 2)) = N3.frac (-51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G029082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G029082P02AtanH5_exact : hsum (-q11EdgeS003G029082P02AtanDown ^ 2) 5 1 = q11EdgeS003G029082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G029082P02AtanDown = N3.frac (-7192664173) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7192664173 : Int) * (-7192664173 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51734417905557773929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P02AtanDown ^ 2) = (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) := pow_two q11EdgeS003G029082P02AtanDown
  have hBridge8 : (q11EdgeS003G029082P02AtanDown ^ 2) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P02AtanDown ^ 2)) = N3.frac (-51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-51734417905557773929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P02AtanDown ^ 2)) * q11EdgeS003G029082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082P02AtanDown ^ 2)) * q11EdgeS003G029082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082P02AtanDown ^ 2)) * q11EdgeS003G029082P02AtanH6)) = q11EdgeS003G029082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P02AtanDown ^ 2) 5 0 q11EdgeS003G029082P02AtanH6 q11EdgeS003G029082P02AtanH5 q11EdgeS003G029082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a13ed8c285fe6364 : q11EdgeS003G029082P02AtanH4 = N3.frac (830670891223907537645135) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G029082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P02AtanH4_exact : hsum (-q11EdgeS003G029082P02AtanDown ^ 2) 4 2 = q11EdgeS003G029082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G029082P02AtanDown = N3.frac (-7192664173) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7192664173 : Int) * (-7192664173 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51734417905557773929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P02AtanDown ^ 2) = (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) := pow_two q11EdgeS003G029082P02AtanDown
  have hBridge8 : (q11EdgeS003G029082P02AtanDown ^ 2) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P02AtanDown ^ 2)) = N3.frac (-51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P02AtanH4 = N3.frac (830670891223907537645135) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a13ed8c285fe6364
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-51734417905557773929 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-51734417905557773929 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P02AtanDown ^ 2)) * q11EdgeS003G029082P02AtanH5) = N3.frac (-51734417905557773929) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-51734417905557773929 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830670891223907537645135 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082P02AtanDown ^ 2)) * q11EdgeS003G029082P02AtanH5)) = N3.frac (830670891223907537645135) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830670891223907537645135 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830670891223907537645135 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082P02AtanDown ^ 2)) * q11EdgeS003G029082P02AtanH5)) = q11EdgeS003G029082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P02AtanDown ^ 2) 4 1 q11EdgeS003G029082P02AtanH5 q11EdgeS003G029082P02AtanH4 q11EdgeS003G029082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5adb6c483b2fbefd : q11EdgeS003G029082P02AtanH3 = N3.frac (564889266386360194606757026132557043486070865199) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G029082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P02AtanH3_exact : hsum (-q11EdgeS003G029082P02AtanDown ^ 2) 3 3 = q11EdgeS003G029082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G029082P02AtanDown = N3.frac (-7192664173) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7192664173 : Int) * (-7192664173 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51734417905557773929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P02AtanDown ^ 2) = (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) := pow_two q11EdgeS003G029082P02AtanDown
  have hBridge8 : (q11EdgeS003G029082P02AtanDown ^ 2) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P02AtanDown ^ 2)) = N3.frac (-51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P02AtanH3 = N3.frac (564889266386360194606757026132557043486070865199) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5adb6c483b2fbefd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P02AtanH4 = N3.frac (830670891223907537645135) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a13ed8c285fe6364
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-51734417905557773929 : Int) * (830670891223907537645135 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-42974275028559756046316824206147217356685415 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P02AtanDown ^ 2)) * q11EdgeS003G029082P02AtanH4) = N3.frac (-42974275028559756046316824206147217356685415) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-42974275028559756046316824206147217356685415 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564889266386360194606757026132557043486070865199 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082P02AtanDown ^ 2)) * q11EdgeS003G029082P02AtanH4)) = N3.frac (564889266386360194606757026132557043486070865199) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564889266386360194606757026132557043486070865199 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564889266386360194606757026132557043486070865199 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082P02AtanDown ^ 2)) * q11EdgeS003G029082P02AtanH4)) = q11EdgeS003G029082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P02AtanDown ^ 2) 3 2 q11EdgeS003G029082P02AtanH4 q11EdgeS003G029082P02AtanH3 q11EdgeS003G029082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_496823d851b1bad2 : q11EdgeS003G029082P02AtanH2 = N3.frac (298785767558478314503241836570451206271836787556111808487520083065322653) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G029082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P02AtanH2_exact : hsum (-q11EdgeS003G029082P02AtanDown ^ 2) 2 4 = q11EdgeS003G029082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G029082P02AtanDown = N3.frac (-7192664173) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7192664173 : Int) * (-7192664173 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51734417905557773929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P02AtanDown ^ 2) = (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) := pow_two q11EdgeS003G029082P02AtanDown
  have hBridge8 : (q11EdgeS003G029082P02AtanDown ^ 2) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P02AtanDown ^ 2)) = N3.frac (-51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P02AtanH2 = N3.frac (298785767558478314503241836570451206271836787556111808487520083065322653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_496823d851b1bad2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P02AtanH3 = N3.frac (564889266386360194606757026132557043486070865199) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5adb6c483b2fbefd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-51734417905557773929 : Int) * (564889266386360194606757026132557043486070865199 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-29224217377595908005205342884491727490373960203611836591349475596871 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P02AtanDown ^ 2)) * q11EdgeS003G029082P02AtanH3) = N3.frac (-29224217377595908005205342884491727490373960203611836591349475596871) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-29224217377595908005205342884491727490373960203611836591349475596871 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298785767558478314503241836570451206271836787556111808487520083065322653 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082P02AtanDown ^ 2)) * q11EdgeS003G029082P02AtanH3)) = N3.frac (298785767558478314503241836570451206271836787556111808487520083065322653) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298785767558478314503241836570451206271836787556111808487520083065322653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298785767558478314503241836570451206271836787556111808487520083065322653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082P02AtanDown ^ 2)) * q11EdgeS003G029082P02AtanH3)) = q11EdgeS003G029082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P02AtanDown ^ 2) 2 3 q11EdgeS003G029082P02AtanH3 q11EdgeS003G029082P02AtanH2 q11EdgeS003G029082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cf97a7d571b1405f : q11EdgeS003G029082P02AtanH1 = N3.frac (37628967334898199710680985212968151210669036277092496287971634903323201324458299276924366994843) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G029082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P02AtanH1_exact : hsum (-q11EdgeS003G029082P02AtanDown ^ 2) 1 5 = q11EdgeS003G029082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G029082P02AtanDown = N3.frac (-7192664173) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7192664173 : Int) * (-7192664173 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51734417905557773929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P02AtanDown ^ 2) = (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) := pow_two q11EdgeS003G029082P02AtanDown
  have hBridge8 : (q11EdgeS003G029082P02AtanDown ^ 2) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P02AtanDown ^ 2)) = N3.frac (-51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P02AtanH1 = N3.frac (37628967334898199710680985212968151210669036277092496287971634903323201324458299276924366994843) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cf97a7d571b1405f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P02AtanH2 = N3.frac (298785767558478314503241836570451206271836787556111808487520083065322653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_496823d851b1bad2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-51734417905557773929 : Int) * (298785767558478314503241836570451206271836787556111808487520083065322653 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-15457507763103163559891108837157205562099637854005623784240600745765095168163053344816513637 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P02AtanDown ^ 2)) * q11EdgeS003G029082P02AtanH2) = N3.frac (-15457507763103163559891108837157205562099637854005623784240600745765095168163053344816513637) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-15457507763103163559891108837157205562099637854005623784240600745765095168163053344816513637 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37628967334898199710680985212968151210669036277092496287971634903323201324458299276924366994843 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082P02AtanDown ^ 2)) * q11EdgeS003G029082P02AtanH2)) = N3.frac (37628967334898199710680985212968151210669036277092496287971634903323201324458299276924366994843) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37628967334898199710680985212968151210669036277092496287971634903323201324458299276924366994843 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37628967334898199710680985212968151210669036277092496287971634903323201324458299276924366994843 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082P02AtanDown ^ 2)) * q11EdgeS003G029082P02AtanH2)) = q11EdgeS003G029082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P02AtanDown ^ 2) 1 4 q11EdgeS003G029082P02AtanH2 q11EdgeS003G029082P02AtanH1 q11EdgeS003G029082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1bfae925c6698923 : q11EdgeS003G029082P02AtanH0 = N3.frac (8531050254185221198397760502678538891706005223995317944471167787157738554515022117764704470188941398757106907647971693) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G029082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P02AtanH0_exact : hsum (-q11EdgeS003G029082P02AtanDown ^ 2) 0 6 = q11EdgeS003G029082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G029082P02AtanDown = N3.frac (-7192664173) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7192664173 : Int) * (-7192664173 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51734417905557773929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P02AtanDown ^ 2) = (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) := pow_two q11EdgeS003G029082P02AtanDown
  have hBridge8 : (q11EdgeS003G029082P02AtanDown ^ 2) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P02AtanDown ^ 2)) = N3.frac (-51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P02AtanH0 = N3.frac (8531050254185221198397760502678538891706005223995317944471167787157738554515022117764704470188941398757106907647971693) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1bfae925c6698923
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P02AtanH1 = N3.frac (37628967334898199710680985212968151210669036277092496287971634903323201324458299276924366994843) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cf97a7d571b1405f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-51734417905557773929 : Int) * (37628967334898199710680985212968151210669036277092496287971634903323201324458299276924366994843 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-1946712721458206011419119008812472956575811764855349556384503199225566624842555269697565634573144705078466502848147 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P02AtanDown ^ 2)) * q11EdgeS003G029082P02AtanH1) = N3.frac (-1946712721458206011419119008812472956575811764855349556384503199225566624842555269697565634573144705078466502848147) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-1946712721458206011419119008812472956575811764855349556384503199225566624842555269697565634573144705078466502848147 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8531050254185221198397760502678538891706005223995317944471167787157738554515022117764704470188941398757106907647971693 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082P02AtanDown ^ 2)) * q11EdgeS003G029082P02AtanH1)) = N3.frac (8531050254185221198397760502678538891706005223995317944471167787157738554515022117764704470188941398757106907647971693) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8531050254185221198397760502678538891706005223995317944471167787157738554515022117764704470188941398757106907647971693 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8531050254185221198397760502678538891706005223995317944471167787157738554515022117764704470188941398757106907647971693 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082P02AtanDown ^ 2)) * q11EdgeS003G029082P02AtanH1)) = q11EdgeS003G029082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P02AtanDown ^ 2) 0 5 q11EdgeS003G029082P02AtanH1 q11EdgeS003G029082P02AtanH0 q11EdgeS003G029082P02AtanH1_exact hBridge33
theorem q11EdgeS003G029082P02AtanP0_exact : (q11EdgeS003G029082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G029082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G029082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b74acec795f0f209 : q11EdgeS003G029082P02AtanP1 = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G029082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P02AtanP1_exact : (q11EdgeS003G029082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G029082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G029082P02AtanP1 = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b74acec795f0f209
  have hBridge2 : q11EdgeS003G029082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082P02AtanDown = N3.frac (-7192664173) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7192664173 : Int) * (-7192664173 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51734417905557773929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P02AtanDown ^ 2) = (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) := pow_two q11EdgeS003G029082P02AtanDown
  have hBridge10 : (q11EdgeS003G029082P02AtanDown ^ 2) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (51734417905557773929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51734417905557773929 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P02AtanP0 * (q11EdgeS003G029082P02AtanDown ^ 2)) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51734417905557773929 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (51734417905557773929 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P02AtanP0 * (q11EdgeS003G029082P02AtanDown ^ 2)) = q11EdgeS003G029082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P02AtanDown ^ 2) 0 q11EdgeS003G029082P02AtanP0 q11EdgeS003G029082P02AtanP1 q11EdgeS003G029082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_05083aad1453e666 : q11EdgeS003G029082P02AtanP2 = N3.frac (2676449996026896808104110709245872097041) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G029082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P02AtanP2_exact : (q11EdgeS003G029082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G029082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G029082P02AtanP2 = N3.frac (2676449996026896808104110709245872097041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_05083aad1453e666
  have hBridge2 : q11EdgeS003G029082P02AtanP1 = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b74acec795f0f209
  have hBridge3 : q11EdgeS003G029082P02AtanDown = N3.frac (-7192664173) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7192664173 : Int) * (-7192664173 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51734417905557773929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P02AtanDown ^ 2) = (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) := pow_two q11EdgeS003G029082P02AtanDown
  have hBridge10 : (q11EdgeS003G029082P02AtanDown ^ 2) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51734417905557773929 : Int) * (51734417905557773929 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2676449996026896808104110709245872097041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P02AtanP1 * (q11EdgeS003G029082P02AtanDown ^ 2)) = N3.frac (2676449996026896808104110709245872097041) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2676449996026896808104110709245872097041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2676449996026896808104110709245872097041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P02AtanP1 * (q11EdgeS003G029082P02AtanDown ^ 2)) = q11EdgeS003G029082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P02AtanDown ^ 2) 1 q11EdgeS003G029082P02AtanP1 q11EdgeS003G029082P02AtanP2 q11EdgeS003G029082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b8ddb7b4832651fe : q11EdgeS003G029082P02AtanP3 = N3.frac (138464582597783923120824610802845683335844854625703027844089) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G029082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P02AtanP3_exact : (q11EdgeS003G029082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G029082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G029082P02AtanP3 = N3.frac (138464582597783923120824610802845683335844854625703027844089) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b8ddb7b4832651fe
  have hBridge2 : q11EdgeS003G029082P02AtanP2 = N3.frac (2676449996026896808104110709245872097041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_05083aad1453e666
  have hBridge3 : q11EdgeS003G029082P02AtanDown = N3.frac (-7192664173) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7192664173 : Int) * (-7192664173 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51734417905557773929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P02AtanDown ^ 2) = (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) := pow_two q11EdgeS003G029082P02AtanDown
  have hBridge10 : (q11EdgeS003G029082P02AtanDown ^ 2) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2676449996026896808104110709245872097041 : Int) * (51734417905557773929 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (138464582597783923120824610802845683335844854625703027844089 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P02AtanP2 * (q11EdgeS003G029082P02AtanDown ^ 2)) = N3.frac (138464582597783923120824610802845683335844854625703027844089) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138464582597783923120824610802845683335844854625703027844089 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (138464582597783923120824610802845683335844854625703027844089 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P02AtanP2 * (q11EdgeS003G029082P02AtanDown ^ 2)) = q11EdgeS003G029082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P02AtanDown ^ 2) 2 q11EdgeS003G029082P02AtanP2 q11EdgeS003G029082P02AtanP3 q11EdgeS003G029082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8da363cabb9f407e : q11EdgeS003G029082P02AtanP4 = N3.frac (7163384581232375939886043188975532429809291256625016808008963712241338920955681) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G029082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P02AtanP4_exact : (q11EdgeS003G029082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G029082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G029082P02AtanP4 = N3.frac (7163384581232375939886043188975532429809291256625016808008963712241338920955681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8da363cabb9f407e
  have hBridge2 : q11EdgeS003G029082P02AtanP3 = N3.frac (138464582597783923120824610802845683335844854625703027844089) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b8ddb7b4832651fe
  have hBridge3 : q11EdgeS003G029082P02AtanDown = N3.frac (-7192664173) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7192664173 : Int) * (-7192664173 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51734417905557773929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P02AtanDown ^ 2) = (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) := pow_two q11EdgeS003G029082P02AtanDown
  have hBridge10 : (q11EdgeS003G029082P02AtanDown ^ 2) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (138464582597783923120824610802845683335844854625703027844089 : Int) * (51734417905557773929 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (7163384581232375939886043188975532429809291256625016808008963712241338920955681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P02AtanP3 * (q11EdgeS003G029082P02AtanDown ^ 2)) = N3.frac (7163384581232375939886043188975532429809291256625016808008963712241338920955681) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7163384581232375939886043188975532429809291256625016808008963712241338920955681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (7163384581232375939886043188975532429809291256625016808008963712241338920955681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P02AtanP3 * (q11EdgeS003G029082P02AtanDown ^ 2)) = q11EdgeS003G029082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P02AtanDown ^ 2) 3 q11EdgeS003G029082P02AtanP3 q11EdgeS003G029082P02AtanP4 q11EdgeS003G029082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1309373bed917fb3 : q11EdgeS003G029082P02AtanP5 = N3.frac (370593531543704705952943718405334389665412525530342864528097962579767790310458239844030375626240649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G029082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P02AtanP5_exact : (q11EdgeS003G029082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G029082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G029082P02AtanP5 = N3.frac (370593531543704705952943718405334389665412525530342864528097962579767790310458239844030375626240649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1309373bed917fb3
  have hBridge2 : q11EdgeS003G029082P02AtanP4 = N3.frac (7163384581232375939886043188975532429809291256625016808008963712241338920955681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8da363cabb9f407e
  have hBridge3 : q11EdgeS003G029082P02AtanDown = N3.frac (-7192664173) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7192664173 : Int) * (-7192664173 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51734417905557773929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P02AtanDown ^ 2) = (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) := pow_two q11EdgeS003G029082P02AtanDown
  have hBridge10 : (q11EdgeS003G029082P02AtanDown ^ 2) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7163384581232375939886043188975532429809291256625016808008963712241338920955681 : Int) * (51734417905557773929 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (370593531543704705952943718405334389665412525530342864528097962579767790310458239844030375626240649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P02AtanP4 * (q11EdgeS003G029082P02AtanDown ^ 2)) = N3.frac (370593531543704705952943718405334389665412525530342864528097962579767790310458239844030375626240649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (370593531543704705952943718405334389665412525530342864528097962579767790310458239844030375626240649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (370593531543704705952943718405334389665412525530342864528097962579767790310458239844030375626240649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P02AtanP4 * (q11EdgeS003G029082P02AtanDown ^ 2)) = q11EdgeS003G029082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P02AtanDown ^ 2) 4 q11EdgeS003G029082P02AtanP4 q11EdgeS003G029082P02AtanP5 q11EdgeS003G029082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d8895b42eee17fae : q11EdgeS003G029082P02AtanP6 = N3.frac (19172440633978526439835849201981372603149377697090733651202292759145710693264668328450901894390288989272814427292239921) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G029082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P02AtanP6_exact : (q11EdgeS003G029082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G029082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G029082P02AtanP6 = N3.frac (19172440633978526439835849201981372603149377697090733651202292759145710693264668328450901894390288989272814427292239921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d8895b42eee17fae
  have hBridge2 : q11EdgeS003G029082P02AtanP5 = N3.frac (370593531543704705952943718405334389665412525530342864528097962579767790310458239844030375626240649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1309373bed917fb3
  have hBridge3 : q11EdgeS003G029082P02AtanDown = N3.frac (-7192664173) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7192664173 : Int) * (-7192664173 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (51734417905557773929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P02AtanDown ^ 2) = (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanDown) := pow_two q11EdgeS003G029082P02AtanDown
  have hBridge10 : (q11EdgeS003G029082P02AtanDown ^ 2) = N3.frac (51734417905557773929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (370593531543704705952943718405334389665412525530342864528097962579767790310458239844030375626240649 : Int) * (51734417905557773929 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (19172440633978526439835849201981372603149377697090733651202292759145710693264668328450901894390288989272814427292239921 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P02AtanP5 * (q11EdgeS003G029082P02AtanDown ^ 2)) = N3.frac (19172440633978526439835849201981372603149377697090733651202292759145710693264668328450901894390288989272814427292239921) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19172440633978526439835849201981372603149377697090733651202292759145710693264668328450901894390288989272814427292239921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (19172440633978526439835849201981372603149377697090733651202292759145710693264668328450901894390288989272814427292239921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P02AtanP5 * (q11EdgeS003G029082P02AtanDown ^ 2)) = q11EdgeS003G029082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P02AtanDown ^ 2) 5 q11EdgeS003G029082P02AtanP5 q11EdgeS003G029082P02AtanP6 q11EdgeS003G029082P02AtanP5_exact hBridge19
def q11EdgeS003G029082P02AtanSeries : QI := ⟨((-60271958873906927448629969280193896497945459168202962547603609227247737340568825724337130009045361158659477764247413223847006615511684053032944733430597 : Rat) / (45045 * 2 ^ 494)), ((-60271958871811538626176996664448143676385564626991611070506622345434704194950357041556916231113581840388841227751542456803379427648003336848613555133627 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G029082P02AtanShifted : QI := ⟨((48078103506855601661004029901600348486237217363039069535004545095259335664900215050954556703789763483101704158253220243392878936269681925088796415167547308936763871691 : Rat) / (4295825958251953125 * 2 ^ 494)), ((48078103507055433511729278368439381257898083966927230869634504622459876309134830190691856348000297291301399717029742573749291349086455954571723704851999269053648530997 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G029082P02AtanPositive : QI := ⟨((297053248715811830788452715888912351844444891380292572432173470053919940732391929264044345827913265356498402496845507861278624120615610458102223092677086369223359402443 : Rat) / (4295825958251953125 * 2 ^ 494)), ((297053248716011662640276551570196571100969695853055992956197535857185665950770690694768558518804551839372466715094647346642024065560226372962692992240237866931039694389 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G029082P02AtanValue : QI := ⟨((371629007621 : Rat) / 274877906944), ((743258015243 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0e887531ecb4eec7 : q11EdgeS003G029082P02AtanSeries.lo = N3.frac (-60271958873906927448629969280193896497945459168202962547603609227247737340568825724337130009045361158659477764247413223847006615511684053032944733430597) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G029082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba9db1afbcba1fde : q11EdgeS003G029082P02AtanSeries.hi = N3.frac (-60271958871811538626176996664448143676385564626991611070506622345434704194950357041556916231113581840388841227751542456803379427648003336848613555133627) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G029082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P02AtanSeries_exact : atser q11EdgeS003G029082P02AtanRatio = q11EdgeS003G029082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G029082P02AtanRatio q11EdgeS003G029082P02AtanDown q11EdgeS003G029082P02AtanUp q11EdgeS003G029082P02AtanH0 q11EdgeS003G029082P02AtanP6 q11EdgeS003G029082P02AtanSeries
    q11EdgeS003G029082P02AtanDown_exact q11EdgeS003G029082P02AtanUp_exact q11EdgeS003G029082P02AtanH0_exact q11EdgeS003G029082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P02AtanDown = N3.frac (-7192664173) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G029082P02AtanUp = N3.frac (-28770656691) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G029082P02AtanH0 = N3.frac (8531050254185221198397760502678538891706005223995317944471167787157738554515022117764704470188941398757106907647971693) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1bfae925c6698923
  have hBridge7 : q11EdgeS003G029082P02AtanP6 = N3.frac (19172440633978526439835849201981372603149377697090733651202292759145710693264668328450901894390288989272814427292239921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d8895b42eee17fae
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7192664173 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7192664172 rfl
  have hBridge11 : q11EdgeS003G029082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-7192664173 : Int) * (8531050254185221198397760502678538891706005223995317944471167787157738554515022117764704470188941398757106907647971693 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-61360979521340583819795696971050397222360910623581963298941771974161155600761006976748776686660945339636749583770385692359254889 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanH0) = N3.frac (-61360979521340583819795696971050397222360910623581963298941771974161155600761006976748776686660945339636749583770385692359254889) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G029082P02AtanDown) = N3.frac (7192664173) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7192664173) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7192664173 : Int) * (19172440633978526439835849201981372603149377697090733651202292759145710693264668328450901894390288989272814427292239921 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (137900926856986753575140552556122059336036275929109766263288209504164671390067772292776598645318861292258953654062407480697050333 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G029082P02AtanDown) * q11EdgeS003G029082P02AtanP6) = N3.frac (137900926856986753575140552556122059336036275929109766263288209504164671390067772292776598645318861292258953654062407480697050333) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137900926856986753575140552556122059336036275929109766263288209504164671390067772292776598645318861292258953654062407480697050333 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (137900926856986753575140552556122059336036275929109766263288209504164671390067772292776598645318861292258953654062407480697050333 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G029082P02AtanDown) * q11EdgeS003G029082P02AtanP6) / (13 : Rat)) = N3.frac (137900926856986753575140552556122059336036275929109766263288209504164671390067772292776598645318861292258953654062407480697050333) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-61360979521340583819795696971050397222360910623581963298941771974161155600761006976748776686660945339636749583770385692359254889 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (137900926856986753575140552556122059336036275929109766263288209504164671390067772292776598645318861292258953654062407480697050333 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-60271958873906927448629969280193896497945459168202962547603609227247737340568825724337130009045361158659477764247413223847006615511684053032944733430597 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanH0) - (((-q11EdgeS003G029082P02AtanDown) * q11EdgeS003G029082P02AtanP6) / (13 : Rat))) = N3.frac (-60271958873906927448629969280193896497945459168202962547603609227247737340568825724337130009045361158659477764247413223847006615511684053032944733430597) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-61360979521340583819795696971050397222360910623581963298941771974161155600761006976748776686660945339636749583770385692359254889 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (137900926856986753575140552556122059336036275929109766263288209504164671390067772292776598645318861292258953654062407480697050333 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-60271958873906927447674315857074978295669735138989036676404877835059006660364238432473268836312191496670535935635353515091652066689031569191714174622907 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanH0) + (((-q11EdgeS003G029082P02AtanDown) * q11EdgeS003G029082P02AtanP6) / (13 : Rat))) = N3.frac (-60271958873906927447674315857074978295669735138989036676404877835059006660364238432473268836312191496670535935635353515091652066689031569191714174622907) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-28770656691 : Int) * 274877906944 - (-7192664173 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G029082P02AtanUp - q11EdgeS003G029082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-60271958873906927447674315857074978295669735138989036676404877835059006660364238432473268836312191496670535935635353515091652066689031569191714174622907 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-60271958871811538626176996664448143676385564626991611070506622345434704194950357041556916231113581840388841227751542456803379427648003336848613555133627 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanH0) + (((-q11EdgeS003G029082P02AtanDown) * q11EdgeS003G029082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G029082P02AtanUp - q11EdgeS003G029082P02AtanDown)) = N3.frac (-60271958871811538626176996664448143676385564626991611070506622345434704194950357041556916231113581840388841227751542456803379427648003336848613555133627) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G029082P02AtanSeries.lo = N3.frac (-60271958873906927448629969280193896497945459168202962547603609227247737340568825724337130009045361158659477764247413223847006615511684053032944733430597) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0e887531ecb4eec7
  have hBridge53 : q11EdgeS003G029082P02AtanSeries.hi = N3.frac (-60271958871811538626176996664448143676385564626991611070506622345434704194950357041556916231113581840388841227751542456803379427648003336848613555133627) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ba9db1afbcba1fde
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-60271958873906927448629969280193896497945459168202962547603609227247737340568825724337130009045361158659477764247413223847006615511684053032944733430597 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-60271958873906927448629969280193896497945459168202962547603609227247737340568825724337130009045361158659477764247413223847006615511684053032944733430597 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanH0) - (((-q11EdgeS003G029082P02AtanDown) * q11EdgeS003G029082P02AtanP6) / (13 : Rat))) = q11EdgeS003G029082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-60271958871811538626176996664448143676385564626991611070506622345434704194950357041556916231113581840388841227751542456803379427648003336848613555133627 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-60271958871811538626176996664448143676385564626991611070506622345434704194950357041556916231113581840388841227751542456803379427648003336848613555133627 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G029082P02AtanDown * q11EdgeS003G029082P02AtanH0) + (((-q11EdgeS003G029082P02AtanDown) * q11EdgeS003G029082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G029082P02AtanUp - q11EdgeS003G029082P02AtanDown)) = q11EdgeS003G029082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_91f9eb6d418dbd6a : q11EdgeS003G029082P02AtanShifted.lo = N3.frac (48078103506855601661004029901600348486237217363039069535004545095259335664900215050954556703789763483101704158253220243392878936269681925088796415167547308936763871691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G029082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2a2358e39a8ed34 : q11EdgeS003G029082P02AtanShifted.hi = N3.frac (48078103507055433511729278368439381257898083966927230869634504622459876309134830190691856348000297291301399717029742573749291349086455954571723704851999269053648530997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G029082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P02AtanShifted_exact : atanS q11EdgeS003G029082P02AtanReduced = q11EdgeS003G029082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G029082P02AtanReduced q11EdgeS003G029082P02AtanRatio q11EdgeS003G029082P02AtanIndex q11EdgeS003G029082P02AtanSeries q11EdgeS003G029082P02AtanShifted
    q11EdgeS003G029082P02AtanIndex_exact q11EdgeS003G029082P02AtanRatio_exact q11EdgeS003G029082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G029082P02AtanSeries.lo = N3.frac (-60271958873906927448629969280193896497945459168202962547603609227247737340568825724337130009045361158659477764247413223847006615511684053032944733430597) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0e887531ecb4eec7
  have hBridge9 : q11EdgeS003G029082P02AtanSeries.hi = N3.frac (-60271958871811538626176996664448143676385564626991611070506622345434704194950357041556916231113581840388841227751542456803379427648003336848613555133627) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ba9db1afbcba1fde
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-60271958873906927448629969280193896497945459168202962547603609227247737340568825724337130009045361158659477764247413223847006615511684053032944733430597 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (48078103506855601661004029901600348486237217363039069535004545095259335664900215050954556703789763483101704158253220243392878936269681925088796415167547308936763871691 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G029082P02AtanSeries.lo) = N3.frac (48078103506855601661004029901600348486237217363039069535004545095259335664900215050954556703789763483101704158253220243392878936269681925088796415167547308936763871691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-60271958871811538626176996664448143676385564626991611070506622345434704194950357041556916231113581840388841227751542456803379427648003336848613555133627 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (48078103507055433511729278368439381257898083966927230869634504622459876309134830190691856348000297291301399717029742573749291349086455954571723704851999269053648530997 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G029082P02AtanSeries.hi) = N3.frac (48078103507055433511729278368439381257898083966927230869634504622459876309134830190691856348000297291301399717029742573749291349086455954571723704851999269053648530997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G029082P02AtanShifted.lo = N3.frac (48078103506855601661004029901600348486237217363039069535004545095259335664900215050954556703789763483101704158253220243392878936269681925088796415167547308936763871691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_91f9eb6d418dbd6a
  have hBridge21 : q11EdgeS003G029082P02AtanShifted.hi = N3.frac (48078103507055433511729278368439381257898083966927230869634504622459876309134830190691856348000297291301399717029742573749291349086455954571723704851999269053648530997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e2a2358e39a8ed34
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (48078103506855601661004029901600348486237217363039069535004545095259335664900215050954556703789763483101704158253220243392878936269681925088796415167547308936763871691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (48078103506855601661004029901600348486237217363039069535004545095259335664900215050954556703789763483101704158253220243392878936269681925088796415167547308936763871691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G029082P02AtanSeries.lo) = q11EdgeS003G029082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (48078103507055433511729278368439381257898083966927230869634504622459876309134830190691856348000297291301399717029742573749291349086455954571723704851999269053648530997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (48078103507055433511729278368439381257898083966927230869634504622459876309134830190691856348000297291301399717029742573749291349086455954571723704851999269053648530997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G029082P02AtanSeries.hi) = q11EdgeS003G029082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G029082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c9e15e3e686052d0 : q11EdgeS003G029082P02AtanPositive.lo = N3.frac (297053248715811830788452715888912351844444891380292572432173470053919940732391929264044345827913265356498402496845507861278624120615610458102223092677086369223359402443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G029082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef6fc7464240c696 : q11EdgeS003G029082P02AtanPositive.hi = N3.frac (297053248716011662640276551570196571100969695853055992956197535857185665950770690694768558518804551839372466715094647346642024065560226372962692992240237866931039694389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G029082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P02AtanPositive_exact : atanP q11EdgeS003G029082P02AtanMagnitude = q11EdgeS003G029082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G029082P02AtanMagnitude q11EdgeS003G029082P02AtanReduced q11EdgeS003G029082P02AtanShifted q11EdgeS003G029082P02AtanPositive
    q11EdgeS003G029082P02AtanReduced_exact q11EdgeS003G029082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P02AtanMagnitude = N3.frac (9423111924277049330429) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (1 : Int) * 2095497579050000000000 < (9423111924277049330429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7327614345227049330428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G029082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G029082P02AtanShifted.lo = N3.frac (48078103506855601661004029901600348486237217363039069535004545095259335664900215050954556703789763483101704158253220243392878936269681925088796415167547308936763871691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_91f9eb6d418dbd6a
  have hBridge24 : q11EdgeS003G029082P02AtanShifted.hi = N3.frac (48078103507055433511729278368439381257898083966927230869634504622459876309134830190691856348000297291301399717029742573749291349086455954571723704851999269053648530997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e2a2358e39a8ed34
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (48078103507055433511729278368439381257898083966927230869634504622459876309134830190691856348000297291301399717029742573749291349086455954571723704851999269053648530997 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (297053248715811830788452715888912351844444891380292572432173470053919940732391929264044345827913265356498402496845507861278624120615610458102223092677086369223359402443 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082P02AtanShifted.hi) = N3.frac (297053248715811830788452715888912351844444891380292572432173470053919940732391929264044345827913265356498402496845507861278624120615610458102223092677086369223359402443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (48078103506855601661004029901600348486237217363039069535004545095259335664900215050954556703789763483101704158253220243392878936269681925088796415167547308936763871691 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (297053248716011662640276551570196571100969695853055992956197535857185665950770690694768558518804551839372466715094647346642024065560226372962692992240237866931039694389 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082P02AtanShifted.lo) = N3.frac (297053248716011662640276551570196571100969695853055992956197535857185665950770690694768558518804551839372466715094647346642024065560226372962692992240237866931039694389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G029082P02AtanPositive.lo = N3.frac (297053248715811830788452715888912351844444891380292572432173470053919940732391929264044345827913265356498402496845507861278624120615610458102223092677086369223359402443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c9e15e3e686052d0
  have hBridge46 : q11EdgeS003G029082P02AtanPositive.hi = N3.frac (297053248716011662640276551570196571100969695853055992956197535857185665950770690694768558518804551839372466715094647346642024065560226372962692992240237866931039694389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ef6fc7464240c696
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (297053248715811830788452715888912351844444891380292572432173470053919940732391929264044345827913265356498402496845507861278624120615610458102223092677086369223359402443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (297053248715811830788452715888912351844444891380292572432173470053919940732391929264044345827913265356498402496845507861278624120615610458102223092677086369223359402443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082P02AtanShifted.hi) = q11EdgeS003G029082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (297053248716011662640276551570196571100969695853055992956197535857185665950770690694768558518804551839372466715094647346642024065560226372962692992240237866931039694389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (297053248716011662640276551570196571100969695853055992956197535857185665950770690694768558518804551839372466715094647346642024065560226372962692992240237866931039694389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082P02AtanShifted.lo) = q11EdgeS003G029082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G029082P02AtanValue_exact : atanI q11EdgeS003G029082P02AtanArgument = q11EdgeS003G029082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G029082P02AtanArgument q11EdgeS003G029082P02AtanMagnitude q11EdgeS003G029082P02AtanPositive q11EdgeS003G029082P02AtanValue
    q11EdgeS003G029082P02AtanMagnitude_exact q11EdgeS003G029082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P02AtanArgument = N3.frac (9423111924277049330429) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (0 : Int) * 2095497579050000000000 ≤ (9423111924277049330429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9423111924277049330429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G029082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082P02AtanPositive.lo = N3.frac (297053248715811830788452715888912351844444891380292572432173470053919940732391929264044345827913265356498402496845507861278624120615610458102223092677086369223359402443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c9e15e3e686052d0
  have hBridge10 : q11EdgeS003G029082P02AtanPositive.hi = N3.frac (297053248716011662640276551570196571100969695853055992956197535857185665950770690694768558518804551839372466715094647346642024065560226372962692992240237866931039694389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ef6fc7464240c696
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1486516030484 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (297053248715811830788452715888912351844444891380292572432173470053919940732391929264044345827913265356498402496845507861278624120615610458102223092677086369223359402443 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 164552123317065215174721971723955552423071364112170192016390735309084162652780994687753138341301160538439559944831584440958141264731446974419059809717645503177601056768 rfl
  have hInt13 : (297053248715811830788452715888912351844444891380292572432173470053919940732391929264044345827913265356498402496845507861278624120615610458102223092677086369223359402443 : Int) * 1099511627776 < ((1486516030484 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 55165319571972081798065602051096285455749891100866722812438522888298446683369540247120593553222270462957946480736792634550380711008460543740066718282354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G029082P02AtanPositive.lo) = N3.frac (1486516030484) 1099511627776 := root129_rdn_cert (1486516030484 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1486516030486 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (297053248716011662640276551570196571100969695853055992956197535857185665950770690694768558518804551839372466715094647346642024065560226372962692992240237866931039694389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 164552125108345922526696250791775989312484066218440782333995988640466605718976214050794935486386024956910333782450007725213046004342226641191867834781535917718963748863 rfl
  have hInt17 : (297053248716011662640276551570196571100969695853055992956197535857185665950770690694768558518804551839372466715094647346642024065560226372962692992240237866931039694389 : Int) * 1099511627776 ≤ (1486516030486 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 55165317780691374446091322983275848566337188994596132494833269556916003617174320884078796408137406044487172643118369350295475971397680876967258693218464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G029082P02AtanPositive.hi) = N3.frac (1486516030486) 1099511627776 := root129_rup_cert (1486516030486 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G029082P02AtanValue.lo = N3.frac (371629007621) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G029082P02AtanValue.hi = N3.frac (743258015243) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1486516030484 : Int) * 274877906944 = (371629007621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G029082P02AtanPositive.lo) = q11EdgeS003G029082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1486516030486 : Int) * 549755813888 = (743258015243 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G029082P02AtanPositive.hi) = q11EdgeS003G029082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G029082P02 : EV := ⟨⟨((-149237706999 : Rat) / 1099511627776), ((-149237706995 : Rat) / 1099511627776)⟩, ⟨((1374206159599 : Rat) / 2199023255552), ((1374206159601 : Rat) / 2199023255552)⟩, ⟨((371629007621 : Rat) / 274877906944), ((743258015243 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G029082P02AtU_exact : edge q11EdgeS003G029082P02U q11EdgeS003G029082Y = q11EdgeS003G029082P02 := by
  refine q11Edge082_exact q11EdgeS003G029082P02U q11EdgeS003G029082Y q11EdgeS003G029082P02LogArgument q11EdgeS003G029082P02AtanArgument q11EdgeS003G029082P02LogValue q11EdgeS003G029082P02AtanValue q11EdgeS003G029082P02
    q11EdgeS003G029082P02LogArgument_exact q11EdgeS003G029082P02AtanArgument_exact q11EdgeS003G029082P02LogValue_exact q11EdgeS003G029082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P02U = N3.frac (9423111924277049330429) (5167468587700631605000) := rfl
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
  have hInt18 : (0 : Int) * 5167468587700631605000 ≤ (9423111924277049330429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9423111924277049330429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G029082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1033493717540126321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033493717540126320 rfl
  have hInt22 : (0 : Int) * 1033493717540126321 ≤ (419099515810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419099515810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G029082P02LogValue.lo = N3.frac (1374206159599) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G029082P02LogValue.hi = N3.frac (1374206159601) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1374206159599 : Int) * (2199023255552 : Int) = (1374206159599 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P02LogValue.lo) = N3.frac (1374206159599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1374206159601 : Int) * (2199023255552 : Int) = (1374206159601 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P02LogValue.hi) = N3.frac (1374206159601) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G029082P02AtanValue.lo = N3.frac (371629007621) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G029082P02AtanValue.hi = N3.frac (743258015243) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1374206159599 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-824817095953 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P02LogValue.lo) - (1 : Rat)) = N3.frac (-824817095953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9423111924277049330429 : Int) * (-824817095953 : Int) * (11363383596688138537993722920960000 : Int) = (-7772343812222281467732170895653837 : Int) * 5167468587700631605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7772343812222281467732170895653837) (11363383596688138537993722920960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2219410858728152058201899008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (419099515810000000 : Int) * (371629007621 : Int) * (2219410858728152058201899008 : Int) = (1216793259022749218656328125 : Int) * 1033493717540126321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G029082Y * q11EdgeS003G029082P02AtanValue.lo) = N3.frac (1216793259022749218656328125) (2219410858728152058201899008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2219410858728152058201899008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7772343812222281467732170895653837 : Int) * 2219410858728152058201899008 + (1216793259022749218656328125 : Int) * 11363383596688138537993722920960000) * (11363383596688138537993722920960000 : Int) = (-1542362326025805468211770895653837 : Int) * 11363383596688138537993722920960000 * 2219410858728152058201899008 := rfl
  have hBridge57 : ((q11EdgeS003G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P02AtanValue.lo)) = N3.frac (-1542362326025805468211770895653837) (11363383596688138537993722920960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1374206159601 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-824817095951 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P02LogValue.hi) - (1 : Rat)) = N3.frac (-824817095951) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9423111924277049330429 : Int) * (-824817095951 : Int) * (11363383596688138537993722920960000 : Int) = (-7772343812203435243883616796992979 : Int) * 5167468587700631605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7772343812203435243883616796992979) (11363383596688138537993722920960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (419099515810000000 : Int) * (743258015243 : Int) * (4438821717456304116403798016 : Int) = (2433586518048772652279921875 : Int) * 1033493717540126321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G029082Y * q11EdgeS003G029082P02AtanValue.hi) = N3.frac (2433586518048772652279921875) (4438821717456304116403798016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7772343812203435243883616796992979 : Int) * 4438821717456304116403798016 + (2433586518048772652279921875 : Int) * 11363383596688138537993722920960000) * (11363383596688138537993722920960000 : Int) = (-1542362325998577254047016796992979 : Int) * 11363383596688138537993722920960000 * 4438821717456304116403798016 := rfl
  have hBridge77 : ((q11EdgeS003G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P02AtanValue.hi)) = N3.frac (-1542362325998577254047016796992979) (11363383596688138537993722920960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11363383596688138537993722920960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-149237706999 : Int) * 11363383596688138537993722920960000 ≤ (-1542362326025805468211770895653837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10776226576781409215487152108863488 rfl
  have hInt80 : (-1542362326025805468211770895653837 : Int) * 1099511627776 < ((-149237706999 : Int)+1) * 11363383596688138537993722920960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 587157019906729322506570812096511 rfl
  have hBridge81 : (rdn ((q11EdgeS003G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P02AtanValue.lo))) = N3.frac (-149237706999) 1099511627776 := root129_rdn_cert (-149237706999 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11363383596688138537993722920960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-149237706995 : Int)-1) * 11363383596688138537993722920960000 < (-1542362325998577254047016796992979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6623813864439312866873664702775295 rfl
  have hInt84 : (-1542362325998577254047016796992979 : Int) * 1099511627776 ≤ (-149237706995 : Int) * 11363383596688138537993722920960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4739569732248825671120058218184704 rfl
  have hBridge85 : (rup ((q11EdgeS003G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P02AtanValue.hi))) = N3.frac (-149237706995) 1099511627776 := root129_rup_cert (-149237706995 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G029082P02.g.lo = N3.frac (-149237706999) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-149237706999 : Int) * 1099511627776 = (-149237706999 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P02AtanValue.lo))) = q11EdgeS003G029082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G029082P02.g.hi = N3.frac (-149237706995) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-149237706995 : Int) * 1099511627776 = (-149237706995 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P02AtanValue.hi))) = q11EdgeS003G029082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G029082P02.l.lo = N3.frac (1374206159599) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1374206159599 : Int) * 2199023255552 = (1374206159599 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P02LogValue.lo) = q11EdgeS003G029082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G029082P02.l.hi = N3.frac (1374206159601) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1374206159601 : Int) * 2199023255552 = (1374206159601 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P02LogValue.hi) = q11EdgeS003G029082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G029082P02.a.lo = N3.frac (371629007621) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (371629007621 : Int) * 274877906944 = (371629007621 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G029082P02AtanValue.lo = q11EdgeS003G029082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G029082P02.a.hi = N3.frac (743258015243) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (743258015243 : Int) * 549755813888 = (743258015243 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G029082P02AtanValue.hi = q11EdgeS003G029082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G029082P02_exact : edge (q11EdgeS003G029082X - pinnedEdge 2) q11EdgeS003G029082Y = q11EdgeS003G029082P02 := by
  rw [q11EdgeS003G029082P02U_exact]
  exact q11EdgeS003G029082P02AtU_exact

end Li2Lean.P0.Q11Data
end
