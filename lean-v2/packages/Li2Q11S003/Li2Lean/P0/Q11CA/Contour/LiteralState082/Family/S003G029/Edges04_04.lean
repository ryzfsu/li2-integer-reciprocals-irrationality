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
def q11EdgeS003G029082P04U : Rat := ((8131244777351891429179 : Rat) / 5167468587700631605000)
def q11EdgeS003G029082P04LogArgument : Rat := ((70508251733016821419191945874095639172614041 : Rat) / 26702731604872760189284668915924876025000000)
def q11EdgeS003G029082P04AtanArgument : Rat := ((198323043350046132419 : Rat) / 51109697050000000000)
theorem q11EdgeS003G029082P04U_exact : q11EdgeS003G029082X - pinnedEdge 4 = q11EdgeS003G029082P04U := by
  have hBridge1 : q11EdgeS003G029082X = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12006846218127365132929 : Int) * 32 - (24 : Int) * 5167468587700631605000) * (5167468587700631605000 : Int) = (8131244777351891429179 : Int) * 5167468587700631605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G029082X - pinnedEdge 4) = N3.frac (8131244777351891429179) (5167468587700631605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G029082P04U = N3.frac (8131244777351891429179) (5167468587700631605000) := rfl
  have hInt9 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8131244777351891429179 : Int) * 5167468587700631605000 = (8131244777351891429179 : Int) * 5167468587700631605000 := rfl
  have hBridge12 : (q11EdgeS003G029082X - pinnedEdge 4) = q11EdgeS003G029082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G029082P04LogArgument_exact : q11EdgeS003G029082P04U ^ 2 + q11EdgeS003G029082Y ^ 2 = q11EdgeS003G029082P04LogArgument := by
  have hBridge1 : q11EdgeS003G029082P04U = N3.frac (8131244777351891429179) (5167468587700631605000) := rfl
  have hInt2 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8131244777351891429179 : Int) * (8131244777351891429179 : Int) * (26702731604872760189284668915924876025000000 : Int) = (66117141629212410420289445874095639172614041 : Int) * 5167468587700631605000 * 5167468587700631605000 := rfl
  have hBridge6 : (q11EdgeS003G029082P04U * q11EdgeS003G029082P04U) = N3.frac (66117141629212410420289445874095639172614041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P04U ^ 2) = (q11EdgeS003G029082P04U * q11EdgeS003G029082P04U) := pow_two q11EdgeS003G029082P04U
  have hBridge8 : (q11EdgeS003G029082P04U ^ 2) = N3.frac (66117141629212410420289445874095639172614041) (26702731604872760189284668915924876025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((66117141629212410420289445874095639172614041 : Int) * 1068109264194910407571386756636995041 + (175644404152176439956100000000000000 : Int) * 26702731604872760189284668915924876025000000) * (26702731604872760189284668915924876025000000 : Int) = (70508251733016821419191945874095639172614041 : Int) * 26702731604872760189284668915924876025000000 * 1068109264194910407571386756636995041 := rfl
  have hBridge21 : ((q11EdgeS003G029082P04U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = N3.frac (70508251733016821419191945874095639172614041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G029082P04LogArgument = N3.frac (70508251733016821419191945874095639172614041) (26702731604872760189284668915924876025000000) := rfl
  have hInt23 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70508251733016821419191945874095639172614041 : Int) * 26702731604872760189284668915924876025000000 = (70508251733016821419191945874095639172614041 : Int) * 26702731604872760189284668915924876025000000 := rfl
  have hBridge26 : ((q11EdgeS003G029082P04U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = q11EdgeS003G029082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G029082P04AtanArgument_exact : q11EdgeS003G029082P04U / q11EdgeS003G029082Y = q11EdgeS003G029082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G029082P04U = N3.frac (8131244777351891429179) (5167468587700631605000) := rfl
  have hBridge2 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51109697050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (419099515810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8131244777351891429179 : Int) * 1033493717540126321 * (51109697050000000000 : Int) = (198323043350046132419 : Int) * 5167468587700631605000 * (419099515810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G029082P04U / q11EdgeS003G029082Y) = N3.frac (198323043350046132419) (51109697050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G029082P04AtanArgument = N3.frac (198323043350046132419) (51109697050000000000) := rfl
  have hInt10 : (51109697050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (51109697050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (198323043350046132419 : Int) * 51109697050000000000 = (198323043350046132419 : Int) * 51109697050000000000 := rfl
  have hBridge13 : (q11EdgeS003G029082P04U / q11EdgeS003G029082Y) = q11EdgeS003G029082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G029082P04LogK : Int := 1
def q11EdgeS003G029082P04LogDown : Rat := ((1451623822269 : Rat) / 1099511627776)
def q11EdgeS003G029082P04LogUp : Rat := ((725811911135 : Rat) / 549755813888)
def q11EdgeS003G029082P04LogY : Rat := ((352112194493 : Rat) / 2551135450045)
theorem q11EdgeS003G029082P04LogK_exact : logRed q11EdgeS003G029082P04LogArgument = q11EdgeS003G029082P04LogK := by
  have hBridge1 : q11EdgeS003G029082P04LogArgument = N3.frac (70508251733016821419191945874095639172614041) (26702731604872760189284668915924876025000000) := rfl
  have hInt2 : (26702731604872760189284668915924876025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8330034351045685279837106407013836894596439 : Int) * 70508251733016821419191945874095639172614041 + (21995358664393289428301644937092380212056296 : Int) * 26702731604872760189284668915924876025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G029082P04LogArgument.num = (70508251733016821419191945874095639172614041 : Int) ∧ q11EdgeS003G029082P04LogArgument.den = (26702731604872760189284668915924876025000000 : Nat) := N3.canonical hInt2 (-8330034351045685279837106407013836894596439) (21995358664393289428301644937092380212056296) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 70508251733016821419191945874095639172614041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (70508251733016821419191945874095639172614041 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 70508251733016821419191945874095639172614041 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (70508251733016821419191945874095639172614041 : Int) * 1 * (53405463209745520378569337831849752050000000 : Int) = (70508251733016821419191945874095639172614041 : Int) * 26702731604872760189284668915924876025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G029082P04LogArgument / pow2z (1 : Int)) = N3.frac (70508251733016821419191945874095639172614041) (53405463209745520378569337831849752050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (70508251733016821419191945874095639172614041 : Int) * 3 ≤ (4 : Int) * 53405463209745520378569337831849752050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2097097639931617256701513705112090682157877 rfl
  have hBridge42 : (q11EdgeS003G029082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (53405463209745520378569337831849752050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53405463209745520378569337831849752049999999 rfl
  have hInt45 : (2 : Int) * 53405463209745520378569337831849752050000000 ≤ (70508251733016821419191945874095639172614041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104713828779559423500437161958587413417842123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G029082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G029082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G029082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 70508251733016821419191945874095639172614041 : Int) - (Nat.log2 26702731604872760189284668915924876025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G029082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G029082P04LogDown_exact : rdn (q11EdgeS003G029082P04LogArgument / pow2z q11EdgeS003G029082P04LogK) = q11EdgeS003G029082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G029082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G029082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P04LogArgument = N3.frac (70508251733016821419191945874095639172614041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53405463209745520378569337831849752050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70508251733016821419191945874095639172614041 : Int) * 1 * (53405463209745520378569337831849752050000000 : Int) = (70508251733016821419191945874095639172614041 : Int) * 26702731604872760189284668915924876025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P04LogArgument / pow2z q11EdgeS003G029082P04LogK) = N3.frac (70508251733016821419191945874095639172614041) (53405463209745520378569337831849752050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (53405463209745520378569337831849752050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1451623822269 : Int) * 53405463209745520378569337831849752050000000 ≤ (70508251733016821419191945874095639172614041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32048739065984797301701101243095659453202816 rfl
  have hInt18 : (70508251733016821419191945874095639172614041 : Int) * 1099511627776 < ((1451623822269 : Int)+1) * 53405463209745520378569337831849752050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21356724143760723076868236588754092596797183 rfl
  have hBridge19 : (rdn (q11EdgeS003G029082P04LogArgument / pow2z q11EdgeS003G029082P04LogK)) = N3.frac (1451623822269) 1099511627776 := root129_rdn_cert (1451623822269 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082P04LogDown = N3.frac (1451623822269) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1451623822269 : Int) * 1099511627776 = (1451623822269 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G029082P04LogArgument / pow2z q11EdgeS003G029082P04LogK)) = q11EdgeS003G029082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082P04LogUp_exact : rup (q11EdgeS003G029082P04LogArgument / pow2z q11EdgeS003G029082P04LogK) = q11EdgeS003G029082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G029082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G029082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P04LogArgument = N3.frac (70508251733016821419191945874095639172614041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53405463209745520378569337831849752050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (70508251733016821419191945874095639172614041 : Int) * 1 * (53405463209745520378569337831849752050000000 : Int) = (70508251733016821419191945874095639172614041 : Int) * 26702731604872760189284668915924876025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P04LogArgument / pow2z q11EdgeS003G029082P04LogK) = N3.frac (70508251733016821419191945874095639172614041) (53405463209745520378569337831849752050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (53405463209745520378569337831849752050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1451623822270 : Int)-1) * 53405463209745520378569337831849752050000000 < (70508251733016821419191945874095639172614041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32048739065984797301701101243095659453202815 rfl
  have hInt18 : (70508251733016821419191945874095639172614041 : Int) * 1099511627776 ≤ (1451623822270 : Int) * 53405463209745520378569337831849752050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21356724143760723076868236588754092596797184 rfl
  have hBridge19 : (rup (q11EdgeS003G029082P04LogArgument / pow2z q11EdgeS003G029082P04LogK)) = N3.frac (1451623822270) 1099511627776 := root129_rup_cert (1451623822270 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082P04LogUp = N3.frac (725811911135) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1451623822270 : Int) * 549755813888 = (725811911135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G029082P04LogArgument / pow2z q11EdgeS003G029082P04LogK)) = q11EdgeS003G029082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082P04LogY_exact : logCoordinate q11EdgeS003G029082P04LogDown = q11EdgeS003G029082P04LogY := by
  have hBridge1 : q11EdgeS003G029082P04LogDown = N3.frac (1451623822269) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1451623822269 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (352112194493 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G029082P04LogDown - (1 : Rat)) = N3.frac (352112194493) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1451623822269 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2551135450045 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G029082P04LogDown + (1 : Rat)) = N3.frac (2551135450045) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (352112194493 : Int) * 1099511627776 * (2551135450045 : Int) = (352112194493 : Int) * 1099511627776 * (2551135450045 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G029082P04LogDown - (1 : Rat)) / (q11EdgeS003G029082P04LogDown + (1 : Rat))) = N3.frac (352112194493) (2551135450045) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G029082P04LogDown = ((q11EdgeS003G029082P04LogDown - (1 : Rat)) / (q11EdgeS003G029082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G029082P04LogDown = N3.frac (352112194493) (2551135450045) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G029082P04LogY = N3.frac (352112194493) (2551135450045) := rfl
  have hInt23 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (352112194493 : Int) * 2551135450045 = (352112194493 : Int) * 2551135450045 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G029082P04LogDown = q11EdgeS003G029082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G029082P04LogH0 : Rat := ((1163459250012812412641313207874882260470760891305412602517085000882771119718492719194486243911319815539303317513606425275464516 : Rat) / 1156033371710671733547058254845929915503067854093003574738851154009506390195779455949219843600496750008088037590151911123046875)
def q11EdgeS003G029082P04LogH1 : Rat := ((59894327861376570652832740708017188874704849510603329920929732700263677236133802692258354626395715809 : Rat) / 177624691194801062954568031238134256678593004724310027413698889814855349570818130497068042166163671875)
def q11EdgeS003G029082P04LogH2 : Rat := ((5533802834944923417739910601918836163169720653129882346035935641642869187616 : Rat) / 27292058944077612984101916431198857482942857115041879724574786787096135296875)
def q11EdgeS003G029082P04LogH3 : Rat := ((608075684917271395178701426628135259508130162775209 : Rat) / 4193428719828835391826206809768308552600406380961875)
def q11EdgeS003G029082P04LogH4 : Rat := ((72707059906835437931265716 : Rat) / 644320916363154164359700475)
def q11EdgeS003G029082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082P04LogP1 : Rat := ((123982997510676259527049 : Rat) / 6508292084476304690502025)
def q11EdgeS003G029082P04LogP2 : Rat := ((15371783671732355566616917216243904537162648401 : Rat) / 42357865856856923149759664745134429824246529100625)
def q11EdgeS003G029082P04LogP3 : Rat := ((1905839816707046612758045149791435206633333827708719199362048536098649 : Rat) / 275677363071491040243453701325240984676190475909513936611866533202991265625)
def q11EdgeS003G029082P04LogP4 : Rat := ((236291733250537458922112106229988441305814707777637687421678488536712068966905845176347856801 : Rat) / 1794188799947485484389576073112467239177707118427374014279786765806619692634526570677454971375390625)
def q11EdgeS003G029082P04LogP5 : Rat := ((29296157375394764511475549480049238204034855292654437983539455768621998381198409746736631857544090185151349038110249 : Rat) / 11677104764754259934818770250968989045485533879727308835745971252621276668644236928779998420207037878869576137274261728515625)
def q11EdgeS003G029082P04LogP6 : Rat := ((3632225406945949029224346954209027679552755831391478859207343410262355655032465633845334038408834634671981139536439351015476748065459625201 : Rat) / 75998008510050691909995357622955196648562615748109142013936649203840967167005238304959357905991202538042994862275044148277712895707110170039306640625)
theorem q11EdgeS003G029082P04LogH6_exact : hsum (q11EdgeS003G029082P04LogY ^ 2) 6 0 = q11EdgeS003G029082P04LogH6 := by
  have hBridge1 : q11EdgeS003G029082P04LogY = N3.frac (352112194493) (2551135450045) := rfl
  have hInt2 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352112194493 : Int) * (352112194493 : Int) * (6508292084476304690502025 : Int) = (123982997510676259527049 : Int) * 2551135450045 * 2551135450045 := rfl
  have hBridge6 : (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) = N3.frac (123982997510676259527049) (6508292084476304690502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P04LogY ^ 2) = (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) := pow_two q11EdgeS003G029082P04LogY
  have hBridge8 : (q11EdgeS003G029082P04LogY ^ 2) = N3.frac (123982997510676259527049) (6508292084476304690502025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G029082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G029082P04LogH5_exact : hsum (q11EdgeS003G029082P04LogY ^ 2) 5 1 = q11EdgeS003G029082P04LogH5 := by
  have hBridge1 : q11EdgeS003G029082P04LogY = N3.frac (352112194493) (2551135450045) := rfl
  have hInt2 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352112194493 : Int) * (352112194493 : Int) * (6508292084476304690502025 : Int) = (123982997510676259527049 : Int) * 2551135450045 * 2551135450045 := rfl
  have hBridge6 : (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) = N3.frac (123982997510676259527049) (6508292084476304690502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P04LogY ^ 2) = (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) := pow_two q11EdgeS003G029082P04LogY
  have hBridge8 : (q11EdgeS003G029082P04LogY ^ 2) = N3.frac (123982997510676259527049) (6508292084476304690502025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123982997510676259527049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6508292084476304690502025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G029082P04LogY ^ 2) * q11EdgeS003G029082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082P04LogY ^ 2) * q11EdgeS003G029082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082P04LogY ^ 2) * q11EdgeS003G029082P04LogH6)) = q11EdgeS003G029082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P04LogY ^ 2) 5 0 q11EdgeS003G029082P04LogH6 q11EdgeS003G029082P04LogH5 q11EdgeS003G029082P04LogH6_exact hBridge32
theorem q11EdgeS003G029082P04LogH4_exact : hsum (q11EdgeS003G029082P04LogY ^ 2) 4 2 = q11EdgeS003G029082P04LogH4 := by
  have hBridge1 : q11EdgeS003G029082P04LogY = N3.frac (352112194493) (2551135450045) := rfl
  have hInt2 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352112194493 : Int) * (352112194493 : Int) * (6508292084476304690502025 : Int) = (123982997510676259527049 : Int) * 2551135450045 * 2551135450045 := rfl
  have hBridge6 : (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) = N3.frac (123982997510676259527049) (6508292084476304690502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P04LogY ^ 2) = (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) := pow_two q11EdgeS003G029082P04LogY
  have hBridge8 : (q11EdgeS003G029082P04LogY ^ 2) = N3.frac (123982997510676259527049) (6508292084476304690502025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P04LogH4 = N3.frac (72707059906835437931265716) (644320916363154164359700475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71591212929239351595522275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123982997510676259527049 : Int) * (1 : Int) * (71591212929239351595522275 : Int) = (123982997510676259527049 : Int) * 6508292084476304690502025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G029082P04LogY ^ 2) * q11EdgeS003G029082P04LogH5) = N3.frac (123982997510676259527049) (71591212929239351595522275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71591212929239351595522275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (644320916363154164359700475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71591212929239351595522275 + (123982997510676259527049 : Int) * 9) * (644320916363154164359700475 : Int) = (72707059906835437931265716 : Int) * 9 * 71591212929239351595522275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082P04LogY ^ 2) * q11EdgeS003G029082P04LogH5)) = N3.frac (72707059906835437931265716) (644320916363154164359700475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (644320916363154164359700475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (644320916363154164359700475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72707059906835437931265716 : Int) * 644320916363154164359700475 = (72707059906835437931265716 : Int) * 644320916363154164359700475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082P04LogY ^ 2) * q11EdgeS003G029082P04LogH5)) = q11EdgeS003G029082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P04LogY ^ 2) 4 1 q11EdgeS003G029082P04LogH5 q11EdgeS003G029082P04LogH4 q11EdgeS003G029082P04LogH5_exact hBridge32
theorem q11EdgeS003G029082P04LogH3_exact : hsum (q11EdgeS003G029082P04LogY ^ 2) 3 3 = q11EdgeS003G029082P04LogH3 := by
  have hBridge1 : q11EdgeS003G029082P04LogY = N3.frac (352112194493) (2551135450045) := rfl
  have hInt2 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352112194493 : Int) * (352112194493 : Int) * (6508292084476304690502025 : Int) = (123982997510676259527049 : Int) * 2551135450045 * 2551135450045 := rfl
  have hBridge6 : (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) = N3.frac (123982997510676259527049) (6508292084476304690502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P04LogY ^ 2) = (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) := pow_two q11EdgeS003G029082P04LogY
  have hBridge8 : (q11EdgeS003G029082P04LogY ^ 2) = N3.frac (123982997510676259527049) (6508292084476304690502025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P04LogH3 = N3.frac (608075684917271395178701426628135259508130162775209) (4193428719828835391826206809768308552600406380961875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P04LogH4 = N3.frac (72707059906835437931265716) (644320916363154164359700475) := rfl
  have hInt19 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (644320916363154164359700475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4193428719828835391826206809768308552600406380961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123982997510676259527049 : Int) * (72707059906835437931265716 : Int) * (4193428719828835391826206809768308552600406380961875 : Int) = (9014439227437767774957596661234037708072108352084 : Int) * 6508292084476304690502025 * 644320916363154164359700475 := rfl
  have hBridge23 : ((q11EdgeS003G029082P04LogY ^ 2) * q11EdgeS003G029082P04LogH4) = N3.frac (9014439227437767774957596661234037708072108352084) (4193428719828835391826206809768308552600406380961875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4193428719828835391826206809768308552600406380961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4193428719828835391826206809768308552600406380961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4193428719828835391826206809768308552600406380961875 + (9014439227437767774957596661234037708072108352084 : Int) * 7) * (4193428719828835391826206809768308552600406380961875 : Int) = (608075684917271395178701426628135259508130162775209 : Int) * 7 * 4193428719828835391826206809768308552600406380961875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082P04LogY ^ 2) * q11EdgeS003G029082P04LogH4)) = N3.frac (608075684917271395178701426628135259508130162775209) (4193428719828835391826206809768308552600406380961875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4193428719828835391826206809768308552600406380961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4193428719828835391826206809768308552600406380961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (608075684917271395178701426628135259508130162775209 : Int) * 4193428719828835391826206809768308552600406380961875 = (608075684917271395178701426628135259508130162775209 : Int) * 4193428719828835391826206809768308552600406380961875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082P04LogY ^ 2) * q11EdgeS003G029082P04LogH4)) = q11EdgeS003G029082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P04LogY ^ 2) 3 2 q11EdgeS003G029082P04LogH4 q11EdgeS003G029082P04LogH3 q11EdgeS003G029082P04LogH4_exact hBridge32
theorem q11EdgeS003G029082P04LogH2_exact : hsum (q11EdgeS003G029082P04LogY ^ 2) 2 4 = q11EdgeS003G029082P04LogH2 := by
  have hBridge1 : q11EdgeS003G029082P04LogY = N3.frac (352112194493) (2551135450045) := rfl
  have hInt2 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352112194493 : Int) * (352112194493 : Int) * (6508292084476304690502025 : Int) = (123982997510676259527049 : Int) * 2551135450045 * 2551135450045 := rfl
  have hBridge6 : (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) = N3.frac (123982997510676259527049) (6508292084476304690502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P04LogY ^ 2) = (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) := pow_two q11EdgeS003G029082P04LogY
  have hBridge8 : (q11EdgeS003G029082P04LogY ^ 2) = N3.frac (123982997510676259527049) (6508292084476304690502025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P04LogH2 = N3.frac (5533802834944923417739910601918836163169720653129882346035935641642869187616) (27292058944077612984101916431198857482942857115041879724574786787096135296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P04LogH3 = N3.frac (608075684917271395178701426628135259508130162775209) (4193428719828835391826206809768308552600406380961875) := rfl
  have hInt19 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4193428719828835391826206809768308552600406380961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27292058944077612984101916431198857482942857115041879724574786787096135296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123982997510676259527049 : Int) * (608075684917271395178701426628135259508130162775209 : Int) * (27292058944077612984101916431198857482942857115041879724574786787096135296875 : Int) = (75391046129400820919527315679064666581149230121506401120978284223642128241 : Int) * 6508292084476304690502025 * 4193428719828835391826206809768308552600406380961875 := rfl
  have hBridge23 : ((q11EdgeS003G029082P04LogY ^ 2) * q11EdgeS003G029082P04LogH3) = N3.frac (75391046129400820919527315679064666581149230121506401120978284223642128241) (27292058944077612984101916431198857482942857115041879724574786787096135296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27292058944077612984101916431198857482942857115041879724574786787096135296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27292058944077612984101916431198857482942857115041879724574786787096135296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27292058944077612984101916431198857482942857115041879724574786787096135296875 + (75391046129400820919527315679064666581149230121506401120978284223642128241 : Int) * 5) * (27292058944077612984101916431198857482942857115041879724574786787096135296875 : Int) = (5533802834944923417739910601918836163169720653129882346035935641642869187616 : Int) * 5 * 27292058944077612984101916431198857482942857115041879724574786787096135296875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082P04LogY ^ 2) * q11EdgeS003G029082P04LogH3)) = N3.frac (5533802834944923417739910601918836163169720653129882346035935641642869187616) (27292058944077612984101916431198857482942857115041879724574786787096135296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27292058944077612984101916431198857482942857115041879724574786787096135296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27292058944077612984101916431198857482942857115041879724574786787096135296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5533802834944923417739910601918836163169720653129882346035935641642869187616 : Int) * 27292058944077612984101916431198857482942857115041879724574786787096135296875 = (5533802834944923417739910601918836163169720653129882346035935641642869187616 : Int) * 27292058944077612984101916431198857482942857115041879724574786787096135296875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082P04LogY ^ 2) * q11EdgeS003G029082P04LogH3)) = q11EdgeS003G029082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P04LogY ^ 2) 2 3 q11EdgeS003G029082P04LogH3 q11EdgeS003G029082P04LogH2 q11EdgeS003G029082P04LogH3_exact hBridge32
theorem q11EdgeS003G029082P04LogH1_exact : hsum (q11EdgeS003G029082P04LogY ^ 2) 1 5 = q11EdgeS003G029082P04LogH1 := by
  have hBridge1 : q11EdgeS003G029082P04LogY = N3.frac (352112194493) (2551135450045) := rfl
  have hInt2 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352112194493 : Int) * (352112194493 : Int) * (6508292084476304690502025 : Int) = (123982997510676259527049 : Int) * 2551135450045 * 2551135450045 := rfl
  have hBridge6 : (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) = N3.frac (123982997510676259527049) (6508292084476304690502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P04LogY ^ 2) = (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) := pow_two q11EdgeS003G029082P04LogY
  have hBridge8 : (q11EdgeS003G029082P04LogY ^ 2) = N3.frac (123982997510676259527049) (6508292084476304690502025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P04LogH1 = N3.frac (59894327861376570652832740708017188874704849510603329920929732700263677236133802692258354626395715809) (177624691194801062954568031238134256678593004724310027413698889814855349570818130497068042166163671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P04LogH2 = N3.frac (5533802834944923417739910601918836163169720653129882346035935641642869187616) (27292058944077612984101916431198857482942857115041879724574786787096135296875) := rfl
  have hInt19 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27292058944077612984101916431198857482942857115041879724574786787096135296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177624691194801062954568031238134256678593004724310027413698889814855349570818130497068042166163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123982997510676259527049 : Int) * (5533802834944923417739910601918836163169720653129882346035935641642869187616 : Int) * (177624691194801062954568031238134256678593004724310027413698889814855349570818130497068042166163671875 : Int) = (686097463109549667976730295305769981840514602499987449696769428645227379194425859902340571007825184 : Int) * 6508292084476304690502025 * 27292058944077612984101916431198857482942857115041879724574786787096135296875 := rfl
  have hBridge23 : ((q11EdgeS003G029082P04LogY ^ 2) * q11EdgeS003G029082P04LogH2) = N3.frac (686097463109549667976730295305769981840514602499987449696769428645227379194425859902340571007825184) (177624691194801062954568031238134256678593004724310027413698889814855349570818130497068042166163671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177624691194801062954568031238134256678593004724310027413698889814855349570818130497068042166163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (177624691194801062954568031238134256678593004724310027413698889814855349570818130497068042166163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 177624691194801062954568031238134256678593004724310027413698889814855349570818130497068042166163671875 + (686097463109549667976730295305769981840514602499987449696769428645227379194425859902340571007825184 : Int) * 3) * (177624691194801062954568031238134256678593004724310027413698889814855349570818130497068042166163671875 : Int) = (59894327861376570652832740708017188874704849510603329920929732700263677236133802692258354626395715809 : Int) * 3 * 177624691194801062954568031238134256678593004724310027413698889814855349570818130497068042166163671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082P04LogY ^ 2) * q11EdgeS003G029082P04LogH2)) = N3.frac (59894327861376570652832740708017188874704849510603329920929732700263677236133802692258354626395715809) (177624691194801062954568031238134256678593004724310027413698889814855349570818130497068042166163671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (177624691194801062954568031238134256678593004724310027413698889814855349570818130497068042166163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (177624691194801062954568031238134256678593004724310027413698889814855349570818130497068042166163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59894327861376570652832740708017188874704849510603329920929732700263677236133802692258354626395715809 : Int) * 177624691194801062954568031238134256678593004724310027413698889814855349570818130497068042166163671875 = (59894327861376570652832740708017188874704849510603329920929732700263677236133802692258354626395715809 : Int) * 177624691194801062954568031238134256678593004724310027413698889814855349570818130497068042166163671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082P04LogY ^ 2) * q11EdgeS003G029082P04LogH2)) = q11EdgeS003G029082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P04LogY ^ 2) 1 4 q11EdgeS003G029082P04LogH2 q11EdgeS003G029082P04LogH1 q11EdgeS003G029082P04LogH2_exact hBridge32
theorem q11EdgeS003G029082P04LogH0_exact : hsum (q11EdgeS003G029082P04LogY ^ 2) 0 6 = q11EdgeS003G029082P04LogH0 := by
  have hBridge1 : q11EdgeS003G029082P04LogY = N3.frac (352112194493) (2551135450045) := rfl
  have hInt2 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352112194493 : Int) * (352112194493 : Int) * (6508292084476304690502025 : Int) = (123982997510676259527049 : Int) * 2551135450045 * 2551135450045 := rfl
  have hBridge6 : (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) = N3.frac (123982997510676259527049) (6508292084476304690502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P04LogY ^ 2) = (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) := pow_two q11EdgeS003G029082P04LogY
  have hBridge8 : (q11EdgeS003G029082P04LogY ^ 2) = N3.frac (123982997510676259527049) (6508292084476304690502025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082P04LogH0 = N3.frac (1163459250012812412641313207874882260470760891305412602517085000882771119718492719194486243911319815539303317513606425275464516) (1156033371710671733547058254845929915503067854093003574738851154009506390195779455949219843600496750008088037590151911123046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082P04LogH1 = N3.frac (59894327861376570652832740708017188874704849510603329920929732700263677236133802692258354626395715809) (177624691194801062954568031238134256678593004724310027413698889814855349570818130497068042166163671875) := rfl
  have hInt19 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (177624691194801062954568031238134256678593004724310027413698889814855349570818130497068042166163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1156033371710671733547058254845929915503067854093003574738851154009506390195779455949219843600496750008088037590151911123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123982997510676259527049 : Int) * (59894327861376570652832740708017188874704849510603329920929732700263677236133802692258354626395715809 : Int) * (1156033371710671733547058254845929915503067854093003574738851154009506390195779455949219843600496750008088037590151911123046875 : Int) = (7425878302140679094254953028952344967693037212409027778233846873264729522713263245266400310823065531215279923454514152417641 : Int) * 6508292084476304690502025 * 177624691194801062954568031238134256678593004724310027413698889814855349570818130497068042166163671875 := rfl
  have hBridge23 : ((q11EdgeS003G029082P04LogY ^ 2) * q11EdgeS003G029082P04LogH1) = N3.frac (7425878302140679094254953028952344967693037212409027778233846873264729522713263245266400310823065531215279923454514152417641) (1156033371710671733547058254845929915503067854093003574738851154009506390195779455949219843600496750008088037590151911123046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1156033371710671733547058254845929915503067854093003574738851154009506390195779455949219843600496750008088037590151911123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1156033371710671733547058254845929915503067854093003574738851154009506390195779455949219843600496750008088037590151911123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1156033371710671733547058254845929915503067854093003574738851154009506390195779455949219843600496750008088037590151911123046875 + (7425878302140679094254953028952344967693037212409027778233846873264729522713263245266400310823065531215279923454514152417641 : Int) * 1) * (1156033371710671733547058254845929915503067854093003574738851154009506390195779455949219843600496750008088037590151911123046875 : Int) = (1163459250012812412641313207874882260470760891305412602517085000882771119718492719194486243911319815539303317513606425275464516 : Int) * 1 * 1156033371710671733547058254845929915503067854093003574738851154009506390195779455949219843600496750008088037590151911123046875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082P04LogY ^ 2) * q11EdgeS003G029082P04LogH1)) = N3.frac (1163459250012812412641313207874882260470760891305412602517085000882771119718492719194486243911319815539303317513606425275464516) (1156033371710671733547058254845929915503067854093003574738851154009506390195779455949219843600496750008088037590151911123046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1156033371710671733547058254845929915503067854093003574738851154009506390195779455949219843600496750008088037590151911123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1156033371710671733547058254845929915503067854093003574738851154009506390195779455949219843600496750008088037590151911123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1163459250012812412641313207874882260470760891305412602517085000882771119718492719194486243911319815539303317513606425275464516 : Int) * 1156033371710671733547058254845929915503067854093003574738851154009506390195779455949219843600496750008088037590151911123046875 = (1163459250012812412641313207874882260470760891305412602517085000882771119718492719194486243911319815539303317513606425275464516 : Int) * 1156033371710671733547058254845929915503067854093003574738851154009506390195779455949219843600496750008088037590151911123046875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082P04LogY ^ 2) * q11EdgeS003G029082P04LogH1)) = q11EdgeS003G029082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082P04LogY ^ 2) 0 5 q11EdgeS003G029082P04LogH1 q11EdgeS003G029082P04LogH0 q11EdgeS003G029082P04LogH1_exact hBridge32
theorem q11EdgeS003G029082P04LogP0_exact : (q11EdgeS003G029082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G029082P04LogP0 := by
  have hBridge1 : q11EdgeS003G029082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G029082P04LogP1_exact : (q11EdgeS003G029082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G029082P04LogP1 := by
  have hBridge1 : q11EdgeS003G029082P04LogP1 = N3.frac (123982997510676259527049) (6508292084476304690502025) := rfl
  have hBridge2 : q11EdgeS003G029082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082P04LogY = N3.frac (352112194493) (2551135450045) := rfl
  have hInt4 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (352112194493 : Int) * (352112194493 : Int) * (6508292084476304690502025 : Int) = (123982997510676259527049 : Int) * 2551135450045 * 2551135450045 := rfl
  have hBridge8 : (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) = N3.frac (123982997510676259527049) (6508292084476304690502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P04LogY ^ 2) = (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) := pow_two q11EdgeS003G029082P04LogY
  have hBridge10 : (q11EdgeS003G029082P04LogY ^ 2) = N3.frac (123982997510676259527049) (6508292084476304690502025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (123982997510676259527049 : Int) * (6508292084476304690502025 : Int) = (123982997510676259527049 : Int) * 1 * 6508292084476304690502025 := rfl
  have hBridge15 : (q11EdgeS003G029082P04LogP0 * (q11EdgeS003G029082P04LogY ^ 2)) = N3.frac (123982997510676259527049) (6508292084476304690502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123982997510676259527049 : Int) * 6508292084476304690502025 = (123982997510676259527049 : Int) * 6508292084476304690502025 := rfl
  have hBridge19 : (q11EdgeS003G029082P04LogP0 * (q11EdgeS003G029082P04LogY ^ 2)) = q11EdgeS003G029082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P04LogY ^ 2) 0 q11EdgeS003G029082P04LogP0 q11EdgeS003G029082P04LogP1 q11EdgeS003G029082P04LogP0_exact hBridge19
theorem q11EdgeS003G029082P04LogP2_exact : (q11EdgeS003G029082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G029082P04LogP2 := by
  have hBridge1 : q11EdgeS003G029082P04LogP2 = N3.frac (15371783671732355566616917216243904537162648401) (42357865856856923149759664745134429824246529100625) := rfl
  have hBridge2 : q11EdgeS003G029082P04LogP1 = N3.frac (123982997510676259527049) (6508292084476304690502025) := rfl
  have hBridge3 : q11EdgeS003G029082P04LogY = N3.frac (352112194493) (2551135450045) := rfl
  have hInt4 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (352112194493 : Int) * (352112194493 : Int) * (6508292084476304690502025 : Int) = (123982997510676259527049 : Int) * 2551135450045 * 2551135450045 := rfl
  have hBridge8 : (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) = N3.frac (123982997510676259527049) (6508292084476304690502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P04LogY ^ 2) = (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) := pow_two q11EdgeS003G029082P04LogY
  have hBridge10 : (q11EdgeS003G029082P04LogY ^ 2) = N3.frac (123982997510676259527049) (6508292084476304690502025) := hBridge9.trans hBridge8
  have hInt11 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42357865856856923149759664745134429824246529100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123982997510676259527049 : Int) * (123982997510676259527049 : Int) * (42357865856856923149759664745134429824246529100625 : Int) = (15371783671732355566616917216243904537162648401 : Int) * 6508292084476304690502025 * 6508292084476304690502025 := rfl
  have hBridge15 : (q11EdgeS003G029082P04LogP1 * (q11EdgeS003G029082P04LogY ^ 2)) = N3.frac (15371783671732355566616917216243904537162648401) (42357865856856923149759664745134429824246529100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42357865856856923149759664745134429824246529100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42357865856856923149759664745134429824246529100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15371783671732355566616917216243904537162648401 : Int) * 42357865856856923149759664745134429824246529100625 = (15371783671732355566616917216243904537162648401 : Int) * 42357865856856923149759664745134429824246529100625 := rfl
  have hBridge19 : (q11EdgeS003G029082P04LogP1 * (q11EdgeS003G029082P04LogY ^ 2)) = q11EdgeS003G029082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P04LogY ^ 2) 1 q11EdgeS003G029082P04LogP1 q11EdgeS003G029082P04LogP2 q11EdgeS003G029082P04LogP1_exact hBridge19
theorem q11EdgeS003G029082P04LogP3_exact : (q11EdgeS003G029082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G029082P04LogP3 := by
  have hBridge1 : q11EdgeS003G029082P04LogP3 = N3.frac (1905839816707046612758045149791435206633333827708719199362048536098649) (275677363071491040243453701325240984676190475909513936611866533202991265625) := rfl
  have hBridge2 : q11EdgeS003G029082P04LogP2 = N3.frac (15371783671732355566616917216243904537162648401) (42357865856856923149759664745134429824246529100625) := rfl
  have hBridge3 : q11EdgeS003G029082P04LogY = N3.frac (352112194493) (2551135450045) := rfl
  have hInt4 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (352112194493 : Int) * (352112194493 : Int) * (6508292084476304690502025 : Int) = (123982997510676259527049 : Int) * 2551135450045 * 2551135450045 := rfl
  have hBridge8 : (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) = N3.frac (123982997510676259527049) (6508292084476304690502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P04LogY ^ 2) = (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) := pow_two q11EdgeS003G029082P04LogY
  have hBridge10 : (q11EdgeS003G029082P04LogY ^ 2) = N3.frac (123982997510676259527049) (6508292084476304690502025) := hBridge9.trans hBridge8
  have hInt11 : (42357865856856923149759664745134429824246529100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (275677363071491040243453701325240984676190475909513936611866533202991265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15371783671732355566616917216243904537162648401 : Int) * (123982997510676259527049 : Int) * (275677363071491040243453701325240984676190475909513936611866533202991265625 : Int) = (1905839816707046612758045149791435206633333827708719199362048536098649 : Int) * 42357865856856923149759664745134429824246529100625 * 6508292084476304690502025 := rfl
  have hBridge15 : (q11EdgeS003G029082P04LogP2 * (q11EdgeS003G029082P04LogY ^ 2)) = N3.frac (1905839816707046612758045149791435206633333827708719199362048536098649) (275677363071491040243453701325240984676190475909513936611866533202991265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (275677363071491040243453701325240984676190475909513936611866533202991265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (275677363071491040243453701325240984676190475909513936611866533202991265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1905839816707046612758045149791435206633333827708719199362048536098649 : Int) * 275677363071491040243453701325240984676190475909513936611866533202991265625 = (1905839816707046612758045149791435206633333827708719199362048536098649 : Int) * 275677363071491040243453701325240984676190475909513936611866533202991265625 := rfl
  have hBridge19 : (q11EdgeS003G029082P04LogP2 * (q11EdgeS003G029082P04LogY ^ 2)) = q11EdgeS003G029082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P04LogY ^ 2) 2 q11EdgeS003G029082P04LogP2 q11EdgeS003G029082P04LogP3 q11EdgeS003G029082P04LogP2_exact hBridge19
theorem q11EdgeS003G029082P04LogP4_exact : (q11EdgeS003G029082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G029082P04LogP4 := by
  have hBridge1 : q11EdgeS003G029082P04LogP4 = N3.frac (236291733250537458922112106229988441305814707777637687421678488536712068966905845176347856801) (1794188799947485484389576073112467239177707118427374014279786765806619692634526570677454971375390625) := rfl
  have hBridge2 : q11EdgeS003G029082P04LogP3 = N3.frac (1905839816707046612758045149791435206633333827708719199362048536098649) (275677363071491040243453701325240984676190475909513936611866533202991265625) := rfl
  have hBridge3 : q11EdgeS003G029082P04LogY = N3.frac (352112194493) (2551135450045) := rfl
  have hInt4 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (352112194493 : Int) * (352112194493 : Int) * (6508292084476304690502025 : Int) = (123982997510676259527049 : Int) * 2551135450045 * 2551135450045 := rfl
  have hBridge8 : (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) = N3.frac (123982997510676259527049) (6508292084476304690502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P04LogY ^ 2) = (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) := pow_two q11EdgeS003G029082P04LogY
  have hBridge10 : (q11EdgeS003G029082P04LogY ^ 2) = N3.frac (123982997510676259527049) (6508292084476304690502025) := hBridge9.trans hBridge8
  have hInt11 : (275677363071491040243453701325240984676190475909513936611866533202991265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1794188799947485484389576073112467239177707118427374014279786765806619692634526570677454971375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1905839816707046612758045149791435206633333827708719199362048536098649 : Int) * (123982997510676259527049 : Int) * (1794188799947485484389576073112467239177707118427374014279786765806619692634526570677454971375390625 : Int) = (236291733250537458922112106229988441305814707777637687421678488536712068966905845176347856801 : Int) * 275677363071491040243453701325240984676190475909513936611866533202991265625 * 6508292084476304690502025 := rfl
  have hBridge15 : (q11EdgeS003G029082P04LogP3 * (q11EdgeS003G029082P04LogY ^ 2)) = N3.frac (236291733250537458922112106229988441305814707777637687421678488536712068966905845176347856801) (1794188799947485484389576073112467239177707118427374014279786765806619692634526570677454971375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1794188799947485484389576073112467239177707118427374014279786765806619692634526570677454971375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1794188799947485484389576073112467239177707118427374014279786765806619692634526570677454971375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236291733250537458922112106229988441305814707777637687421678488536712068966905845176347856801 : Int) * 1794188799947485484389576073112467239177707118427374014279786765806619692634526570677454971375390625 = (236291733250537458922112106229988441305814707777637687421678488536712068966905845176347856801 : Int) * 1794188799947485484389576073112467239177707118427374014279786765806619692634526570677454971375390625 := rfl
  have hBridge19 : (q11EdgeS003G029082P04LogP3 * (q11EdgeS003G029082P04LogY ^ 2)) = q11EdgeS003G029082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P04LogY ^ 2) 3 q11EdgeS003G029082P04LogP3 q11EdgeS003G029082P04LogP4 q11EdgeS003G029082P04LogP3_exact hBridge19
theorem q11EdgeS003G029082P04LogP5_exact : (q11EdgeS003G029082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G029082P04LogP5 := by
  have hBridge1 : q11EdgeS003G029082P04LogP5 = N3.frac (29296157375394764511475549480049238204034855292654437983539455768621998381198409746736631857544090185151349038110249) (11677104764754259934818770250968989045485533879727308835745971252621276668644236928779998420207037878869576137274261728515625) := rfl
  have hBridge2 : q11EdgeS003G029082P04LogP4 = N3.frac (236291733250537458922112106229988441305814707777637687421678488536712068966905845176347856801) (1794188799947485484389576073112467239177707118427374014279786765806619692634526570677454971375390625) := rfl
  have hBridge3 : q11EdgeS003G029082P04LogY = N3.frac (352112194493) (2551135450045) := rfl
  have hInt4 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (352112194493 : Int) * (352112194493 : Int) * (6508292084476304690502025 : Int) = (123982997510676259527049 : Int) * 2551135450045 * 2551135450045 := rfl
  have hBridge8 : (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) = N3.frac (123982997510676259527049) (6508292084476304690502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P04LogY ^ 2) = (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) := pow_two q11EdgeS003G029082P04LogY
  have hBridge10 : (q11EdgeS003G029082P04LogY ^ 2) = N3.frac (123982997510676259527049) (6508292084476304690502025) := hBridge9.trans hBridge8
  have hInt11 : (1794188799947485484389576073112467239177707118427374014279786765806619692634526570677454971375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11677104764754259934818770250968989045485533879727308835745971252621276668644236928779998420207037878869576137274261728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (236291733250537458922112106229988441305814707777637687421678488536712068966905845176347856801 : Int) * (123982997510676259527049 : Int) * (11677104764754259934818770250968989045485533879727308835745971252621276668644236928779998420207037878869576137274261728515625 : Int) = (29296157375394764511475549480049238204034855292654437983539455768621998381198409746736631857544090185151349038110249 : Int) * 1794188799947485484389576073112467239177707118427374014279786765806619692634526570677454971375390625 * 6508292084476304690502025 := rfl
  have hBridge15 : (q11EdgeS003G029082P04LogP4 * (q11EdgeS003G029082P04LogY ^ 2)) = N3.frac (29296157375394764511475549480049238204034855292654437983539455768621998381198409746736631857544090185151349038110249) (11677104764754259934818770250968989045485533879727308835745971252621276668644236928779998420207037878869576137274261728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11677104764754259934818770250968989045485533879727308835745971252621276668644236928779998420207037878869576137274261728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11677104764754259934818770250968989045485533879727308835745971252621276668644236928779998420207037878869576137274261728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29296157375394764511475549480049238204034855292654437983539455768621998381198409746736631857544090185151349038110249 : Int) * 11677104764754259934818770250968989045485533879727308835745971252621276668644236928779998420207037878869576137274261728515625 = (29296157375394764511475549480049238204034855292654437983539455768621998381198409746736631857544090185151349038110249 : Int) * 11677104764754259934818770250968989045485533879727308835745971252621276668644236928779998420207037878869576137274261728515625 := rfl
  have hBridge19 : (q11EdgeS003G029082P04LogP4 * (q11EdgeS003G029082P04LogY ^ 2)) = q11EdgeS003G029082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P04LogY ^ 2) 4 q11EdgeS003G029082P04LogP4 q11EdgeS003G029082P04LogP5 q11EdgeS003G029082P04LogP4_exact hBridge19
theorem q11EdgeS003G029082P04LogP6_exact : (q11EdgeS003G029082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G029082P04LogP6 := by
  have hBridge1 : q11EdgeS003G029082P04LogP6 = N3.frac (3632225406945949029224346954209027679552755831391478859207343410262355655032465633845334038408834634671981139536439351015476748065459625201) (75998008510050691909995357622955196648562615748109142013936649203840967167005238304959357905991202538042994862275044148277712895707110170039306640625) := rfl
  have hBridge2 : q11EdgeS003G029082P04LogP5 = N3.frac (29296157375394764511475549480049238204034855292654437983539455768621998381198409746736631857544090185151349038110249) (11677104764754259934818770250968989045485533879727308835745971252621276668644236928779998420207037878869576137274261728515625) := rfl
  have hBridge3 : q11EdgeS003G029082P04LogY = N3.frac (352112194493) (2551135450045) := rfl
  have hInt4 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (352112194493 : Int) * (352112194493 : Int) * (6508292084476304690502025 : Int) = (123982997510676259527049 : Int) * 2551135450045 * 2551135450045 := rfl
  have hBridge8 : (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) = N3.frac (123982997510676259527049) (6508292084476304690502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P04LogY ^ 2) = (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) := pow_two q11EdgeS003G029082P04LogY
  have hBridge10 : (q11EdgeS003G029082P04LogY ^ 2) = N3.frac (123982997510676259527049) (6508292084476304690502025) := hBridge9.trans hBridge8
  have hInt11 : (11677104764754259934818770250968989045485533879727308835745971252621276668644236928779998420207037878869576137274261728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (75998008510050691909995357622955196648562615748109142013936649203840967167005238304959357905991202538042994862275044148277712895707110170039306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29296157375394764511475549480049238204034855292654437983539455768621998381198409746736631857544090185151349038110249 : Int) * (123982997510676259527049 : Int) * (75998008510050691909995357622955196648562615748109142013936649203840967167005238304959357905991202538042994862275044148277712895707110170039306640625 : Int) = (3632225406945949029224346954209027679552755831391478859207343410262355655032465633845334038408834634671981139536439351015476748065459625201 : Int) * 11677104764754259934818770250968989045485533879727308835745971252621276668644236928779998420207037878869576137274261728515625 * 6508292084476304690502025 := rfl
  have hBridge15 : (q11EdgeS003G029082P04LogP5 * (q11EdgeS003G029082P04LogY ^ 2)) = N3.frac (3632225406945949029224346954209027679552755831391478859207343410262355655032465633845334038408834634671981139536439351015476748065459625201) (75998008510050691909995357622955196648562615748109142013936649203840967167005238304959357905991202538042994862275044148277712895707110170039306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75998008510050691909995357622955196648562615748109142013936649203840967167005238304959357905991202538042994862275044148277712895707110170039306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (75998008510050691909995357622955196648562615748109142013936649203840967167005238304959357905991202538042994862275044148277712895707110170039306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3632225406945949029224346954209027679552755831391478859207343410262355655032465633845334038408834634671981139536439351015476748065459625201 : Int) * 75998008510050691909995357622955196648562615748109142013936649203840967167005238304959357905991202538042994862275044148277712895707110170039306640625 = (3632225406945949029224346954209027679552755831391478859207343410262355655032465633845334038408834634671981139536439351015476748065459625201 : Int) * 75998008510050691909995357622955196648562615748109142013936649203840967167005238304959357905991202538042994862275044148277712895707110170039306640625 := rfl
  have hBridge19 : (q11EdgeS003G029082P04LogP5 * (q11EdgeS003G029082P04LogY ^ 2)) = q11EdgeS003G029082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P04LogY ^ 2) 5 q11EdgeS003G029082P04LogP5 q11EdgeS003G029082P04LogP6 q11EdgeS003G029082P04LogP5_exact hBridge19
def q11EdgeS003G029082P04LogPositive : QI := ⟨((266896519421 : Rat) / 274877906944), ((1067586077715 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G029082P04LogPositive_exact : logPos q11EdgeS003G029082P04LogArgument q11EdgeS003G029082P04LogK = q11EdgeS003G029082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G029082P04LogArgument q11EdgeS003G029082P04LogK q11EdgeS003G029082P04LogDown q11EdgeS003G029082P04LogUp q11EdgeS003G029082P04LogY q11EdgeS003G029082P04LogH0 q11EdgeS003G029082P04LogP6 q11EdgeS003G029082P04LogPositive
    q11EdgeS003G029082P04LogDown_exact q11EdgeS003G029082P04LogUp_exact q11EdgeS003G029082P04LogY_exact q11EdgeS003G029082P04LogH0_exact q11EdgeS003G029082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P04LogDown = N3.frac (1451623822269) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G029082P04LogUp = N3.frac (725811911135) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G029082P04LogY = N3.frac (352112194493) (2551135450045) := rfl
  have hBridge7 : q11EdgeS003G029082P04LogH0 = N3.frac (1163459250012812412641313207874882260470760891305412602517085000882771119718492719194486243911319815539303317513606425275464516) (1156033371710671733547058254845929915503067854093003574738851154009506390195779455949219843600496750008088037590151911123046875) := rfl
  have hBridge8 : q11EdgeS003G029082P04LogP6 = N3.frac (3632225406945949029224346954209027679552755831391478859207343410262355655032465633845334038408834634671981139536439351015476748065459625201) (75998008510050691909995357622955196648562615748109142013936649203840967167005238304959357905991202538042994862275044148277712895707110170039306640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1451623822269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1451623822268 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G029082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2551135450045 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2551135450044 rfl
  have hInt15 : (0 : Int) * 2551135450045 ≤ (352112194493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 352112194493 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G029082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1156033371710671733547058254845929915503067854093003574738851154009506390195779455949219843600496750008088037590151911123046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2949197716006143304491834785162203717123447832529727069927192832130309690960413198012578218370397789517443533167533073042811030824755859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (352112194493 : Int) * (1163459250012812412641313207874882260470760891305412602517085000882771119718492719194486243911319815539303317513606425275464516 : Int) * (2949197716006143304491834785162203717123447832529727069927192832130309690960413198012578218370397789517443533167533073042811030824755859375 : Int) = (409668189725191316981882648098170281708356044699029474961109135186247381199121295749813374609315679933500053422071118790448832758712110388 : Int) * 2551135450045 * 1156033371710671733547058254845929915503067854093003574738851154009506390195779455949219843600496750008088037590151911123046875 := rfl
  have hBridge21 : (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogH0) = N3.frac (409668189725191316981882648098170281708356044699029474961109135186247381199121295749813374609315679933500053422071118790448832758712110388) (2949197716006143304491834785162203717123447832529727069927192832130309690960413198012578218370397789517443533167533073042811030824755859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2949197716006143304491834785162203717123447832529727069927192832130309690960413198012578218370397789517443533167533073042811030824755859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2949197716006143304491834785162203717123447832529727069927192832130309690960413198012578218370397789517443533167533073042811030824755859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (409668189725191316981882648098170281708356044699029474961109135186247381199121295749813374609315679933500053422071118790448832758712110388 : Int) * (2949197716006143304491834785162203717123447832529727069927192832130309690960413198012578218370397789517443533167533073042811030824755859375 : Int) = (819336379450382633963765296196340563416712089398058949922218270372494762398242591499626749218631359867000106844142237580897665517424220776 : Int) * 1 * 2949197716006143304491834785162203717123447832529727069927192832130309690960413198012578218370397789517443533167533073042811030824755859375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogH0)) = N3.frac (819336379450382633963765296196340563416712089398058949922218270372494762398242591499626749218631359867000106844142237580897665517424220776) (2949197716006143304491834785162203717123447832529727069927192832130309690960413198012578218370397789517443533167533073042811030824755859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (75998008510050691909995357622955196648562615748109142013936649203840967167005238304959357905991202538042994862275044148277712895707110170039306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (193881213642811911811569647303298527024902264428914820369503091228760116716205977297994964486935095288701061931529667545788706799833058652149623021970616455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (352112194493 : Int) * (3632225406945949029224346954209027679552755831391478859207343410262355655032465633845334038408834634671981139536439351015476748065459625201 : Int) * (193881213642811911811569647303298527024902264428914820369503091228760116716205977297994964486935095288701061931529667545788706799833058652149623021970616455078125 : Int) = (1278950858932968077716707795671361319279100440557056318896113866688140466561129953493886782412764713133095224262082504625460245767944281044213396218093 : Int) * 2551135450045 * 75998008510050691909995357622955196648562615748109142013936649203840967167005238304959357905991202538042994862275044148277712895707110170039306640625 := rfl
  have hBridge31 : (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogP6) = N3.frac (1278950858932968077716707795671361319279100440557056318896113866688140466561129953493886782412764713133095224262082504625460245767944281044213396218093) (193881213642811911811569647303298527024902264428914820369503091228760116716205977297994964486935095288701061931529667545788706799833058652149623021970616455078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2551135450045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (352112194493 : Int) * (352112194493 : Int) * (6508292084476304690502025 : Int) = (123982997510676259527049 : Int) * 2551135450045 * 2551135450045 := rfl
  have hBridge36 : (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) = N3.frac (123982997510676259527049) (6508292084476304690502025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G029082P04LogY ^ 2) = (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogY) := pow_two q11EdgeS003G029082P04LogY
  have hBridge38 : (q11EdgeS003G029082P04LogY ^ 2) = N3.frac (123982997510676259527049) (6508292084476304690502025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6508292084476304690502025 - (123982997510676259527049 : Int) * 1) * (6508292084476304690502025 : Int) = (6384309086965628430974976 : Int) * 1 * 6508292084476304690502025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G029082P04LogY ^ 2)) = N3.frac (6384309086965628430974976) (6508292084476304690502025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (193881213642811911811569647303298527024902264428914820369503091228760116716205977297994964486935095288701061931529667545788706799833058652149623021970616455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6508292084476304690502025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (190187775530871691856841216702567506271414130940110370461162308176509166712313104114959495673028359236901476174692122931429263086509783541863930449100800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6384309086965628430974976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1278950858932968077716707795671361319279100440557056318896113866688140466561129953493886782412764713133095224262082504625460245767944281044213396218093 : Int) * 6508292084476304690502025 * (190187775530871691856841216702567506271414130940110370461162308176509166712313104114959495673028359236901476174692122931429263086509783541863930449100800000000000 : Int) = (1278950858932968077716707795671361319279100440557056318896113866688140466561129953493886782412764713133095224262082504625460245767944281044213396218093 : Int) * 193881213642811911811569647303298527024902264428914820369503091228760116716205977297994964486935095288701061931529667545788706799833058652149623021970616455078125 * (6384309086965628430974976 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogP6) / ((1 : Rat) - (q11EdgeS003G029082P04LogY ^ 2))) = N3.frac (1278950858932968077716707795671361319279100440557056318896113866688140466561129953493886782412764713133095224262082504625460245767944281044213396218093) (190187775530871691856841216702567506271414130940110370461162308176509166712313104114959495673028359236901476174692122931429263086509783541863930449100800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (190187775530871691856841216702567506271414130940110370461162308176509166712313104114959495673028359236901476174692122931429263086509783541863930449100800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (95093887765435845928420608351283753135707065470055185230581154088254583356156552057479747836514179618450738087346061465714631543254891770931965224550400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1278950858932968077716707795671361319279100440557056318896113866688140466561129953493886782412764713133095224262082504625460245767944281044213396218093 : Int) * (95093887765435845928420608351283753135707065470055185230581154088254583356156552057479747836514179618450738087346061465714631543254891770931965224550400000000000 : Int) = (1278950858932968077716707795671361319279100440557056318896113866688140466561129953493886782412764713133095224262082504625460245767944281044213396218093 : Int) * 1 * 190187775530871691856841216702567506271414130940110370461162308176509166712313104114959495673028359236901476174692122931429263086509783541863930449100800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogP6) / ((1 : Rat) - (q11EdgeS003G029082P04LogY ^ 2)))) = N3.frac (1278950858932968077716707795671361319279100440557056318896113866688140466561129953493886782412764713133095224262082504625460245767944281044213396218093) (95093887765435845928420608351283753135707065470055185230581154088254583356156552057479747836514179618450738087346061465714631543254891770931965224550400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G029082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G029082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G029082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G029082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((725811911135 : Int) * 1099511627776 - (1451623822269 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G029082P04LogUp - q11EdgeS003G029082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1451623822269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1451623822269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1451623822269 : Int) = (1 : Int) * 1099511627776 * (1451623822269 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G029082P04LogUp - q11EdgeS003G029082P04LogDown) / q11EdgeS003G029082P04LogDown) = N3.frac (1) (1451623822269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2949197716006143304491834785162203717123447832529727069927192832130309690960413198012578218370397789517443533167533073042811030824755859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (95093887765435845928420608351283753135707065470055185230581154088254583356156552057479747836514179618450738087346061465714631543254891770931965224550400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3138098296259382915637880075592363853478333160511821112609178084912401250753166217896831678604967927408874356882420028368582840927411428440754852410163200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((819336379450382633963765296196340563416712089398058949922218270372494762398242591499626749218631359867000106844142237580897665517424220776 : Int) * 95093887765435845928420608351283753135707065470055185230581154088254583356156552057479747836514179618450738087346061465714631543254891770931965224550400000000000 - (1278950858932968077716707795671361319279100440557056318896113866688140466561129953493886782412764713133095224262082504625460245767944281044213396218093 : Int) * 2949197716006143304491834785162203717123447832529727069927192832130309690960413198012578218370397789517443533167533073042811030824755859375) * (3138098296259382915637880075592363853478333160511821112609178084912401250753166217896831678604967927408874356882420028368582840927411428440754852410163200000000000 : Int) = (871816115392227294775356974585763629035792999799088100887829923434449090626455304656113528617711150114937989451832644926605484970940474721093762229444034384019827 : Int) * 2949197716006143304491834785162203717123447832529727069927192832130309690960413198012578218370397789517443533167533073042811030824755859375 * 95093887765435845928420608351283753135707065470055185230581154088254583356156552057479747836514179618450738087346061465714631543254891770931965224550400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogP6) / ((1 : Rat) - (q11EdgeS003G029082P04LogY ^ 2))))) = N3.frac (871816115392227294775356974585763629035792999799088100887829923434449090626455304656113528617711150114937989451832644926605484970940474721093762229444034384019827) (3138098296259382915637880075592363853478333160511821112609178084912401250753166217896831678604967927408874356882420028368582840927411428440754852410163200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G029082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3138098296259382915637880075592363853478333160511821112609178084912401250753166217896831678604967927408874356882420028368582840927411428440754852410163200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (30645491174408036285526172613206678256624347270623253052824004735472668464386388846648746861376639916102288641429883089536941805931752230866746605568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((871816115392227294775356974585763629035792999799088100887829923434449090626455304656113528617711150114937989451832644926605484970940474721093762229444034384019827 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3138098296259382915637880075592363853478333160511821112609178084912401250753166217896831678604967927408874356882420028368582840927411428440754852410163200000000000) * (30645491174408036285526172613206678256624347270623253052824004735472668464386388846648746861376639916102288641429883089536941805931752230866746605568000000000000000000000 : Int) = (29755665056292837234080587407686853813102913560612460693608860879837695191062650023007884763184414650871779510991396738300900859655940699506553406093606342672351838080731 : Int) * 3138098296259382915637880075592363853478333160511821112609178084912401250753166217896831678604967927408874356882420028368582840927411428440754852410163200000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogP6) / ((1 : Rat) - (q11EdgeS003G029082P04LogY ^ 2))))) + ((q11EdgeS003G029082P04LogK : Rat) * L2.lo)) = N3.frac (29755665056292837234080587407686853813102913560612460693608860879837695191062650023007884763184414650871779510991396738300900859655940699506553406093606342672351838080731) (30645491174408036285526172613206678256624347270623253052824004735472668464386388846648746861376639916102288641429883089536941805931752230866746605568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2949197716006143304491834785162203717123447832529727069927192832130309690960413198012578218370397789517443533167533073042811030824755859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (95093887765435845928420608351283753135707065470055185230581154088254583356156552057479747836514179618450738087346061465714631543254891770931965224550400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (627619659251876583127576015118472770695666632102364222521835616982480250150633243579366335720993585481774871376484005673716568185482285688150970482032640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((819336379450382633963765296196340563416712089398058949922218270372494762398242591499626749218631359867000106844142237580897665517424220776 : Int) * 95093887765435845928420608351283753135707065470055185230581154088254583356156552057479747836514179618450738087346061465714631543254891770931965224550400000000000 + (1278950858932968077716707795671361319279100440557056318896113866688140466561129953493886782412764713133095224262082504625460245767944281044213396218093 : Int) * 2949197716006143304491834785162203717123447832529727069927192832130309690960413198012578218370397789517443533167533073042811030824755859375) * (627619659251876583127576015118472770695666632102364222521835616982480250150633243579366335720993585481774871376484005673716568185482285688150970482032640000000000 : Int) = (174363223095327610292986573543013268710020569374301745992919128096318521165574515089829621109661535550836092103723385945580586055244170188355616955672423706882793 : Int) * 2949197716006143304491834785162203717123447832529727069927192832130309690960413198012578218370397789517443533167533073042811030824755859375 * 95093887765435845928420608351283753135707065470055185230581154088254583356156552057479747836514179618450738087346061465714631543254891770931965224550400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogP6) / ((1 : Rat) - (q11EdgeS003G029082P04LogY ^ 2))))) = N3.frac (174363223095327610292986573543013268710020569374301745992919128096318521165574515089829621109661535550836092103723385945580586055244170188355616955672423706882793) (627619659251876583127576015118472770695666632102364222521835616982480250150633243579366335720993585481774871376484005673716568185482285688150970482032640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (627619659251876583127576015118472770695666632102364222521835616982480250150633243579366335720993585481774871376484005673716568185482285688150970482032640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1451623822269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (627619659251876583127576015118472770695666632102364222521835616982480250150633243579366335720993585481774871376484005673716568185482285688150970482032640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((174363223095327610292986573543013268710020569374301745992919128096318521165574515089829621109661535550836092103723385945580586055244170188355616955672423706882793 : Int) * 1451623822269 + (1 : Int) * 627619659251876583127576015118472770695666632102364222521835616982480250150633243579366335720993585481774871376484005673716568185482285688150970482032640000000000) * (627619659251876583127576015118472770695666632102364222521835616982480250150633243579366335720993585481774871376484005673716568185482285688150970482032640000000000 : Int) = (174363223095759967250501130342258300826971843222462508655676751996927142334729426599436937300078117375503153178342713488073812579838252409933869732570983706882793 : Int) * 627619659251876583127576015118472770695666632102364222521835616982480250150633243579366335720993585481774871376484005673716568185482285688150970482032640000000000 * 1451623822269 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogP6) / ((1 : Rat) - (q11EdgeS003G029082P04LogY ^ 2))))) + ((q11EdgeS003G029082P04LogUp - q11EdgeS003G029082P04LogDown) / q11EdgeS003G029082P04LogDown)) = N3.frac (174363223095759967250501130342258300826971843222462508655676751996927142334729426599436937300078117375503153178342713488073812579838252409933869732570983706882793) (627619659251876583127576015118472770695666632102364222521835616982480250150633243579366335720993585481774871376484005673716568185482285688150970482032640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G029082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (627619659251876583127576015118472770695666632102364222521835616982480250150633243579366335720993585481774871376484005673716568185482285688150970482032640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (30645491174408036285526172613206678256624347270623253052824004735472668464386388846648746861376639916102288641429883089536941805931752230866746605568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((174363223095759967250501130342258300826971843222462508655676751996927142334729426599436937300078117375503153178342713488073812579838252409933869732570983706882793 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 627619659251876583127576015118472770695666632102364222521835616982480250150633243579366335720993585481774871376484005673716568185482285688150970482032640000000000) * (30645491174408036285526172613206678256624347270623253052824004735472668464386388846648746861376639916102288641429883089536941805931752230866746605568000000000000000000000 : Int) = (29755665057138272209474012948915245004652758251909499817085737537168734665279456726386630457846842414352976855898485512140475589002944677601711309163316260434411338592549 : Int) * 627619659251876583127576015118472770695666632102364222521835616982480250150633243579366335720993585481774871376484005673716568185482285688150970482032640000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogP6) / ((1 : Rat) - (q11EdgeS003G029082P04LogY ^ 2))))) + ((q11EdgeS003G029082P04LogUp - q11EdgeS003G029082P04LogDown) / q11EdgeS003G029082P04LogDown)) + ((q11EdgeS003G029082P04LogK : Rat) * L2.hi)) = N3.frac (29755665057138272209474012948915245004652758251909499817085737537168734665279456726386630457846842414352976855898485512140475589002944677601711309163316260434411338592549) (30645491174408036285526172613206678256624347270623253052824004735472668464386388846648746861376639916102288641429883089536941805931752230866746605568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (30645491174408036285526172613206678256624347270623253052824004735472668464386388846648746861376639916102288641429883089536941805931752230866746605568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1067586077684 : Int) * 30645491174408036285526172613206678256624347270623253052824004735472668464386388846648746861376639916102288641429883089536941805931752230866746605568000000000000000000000 ≤ (29755665056292837234080587407686853813102913560612460693608860879837695191062650023007884763184414650871779510991396738300900859655940699506553406093606342672351838080731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16065920739732883129962673296782873575841091989738550743163672530237343363022997840631349398899863552161922395617106272258196678631771209196112313323619318330125509984256 rfl
  have hInt114 : (29755665056292837234080587407686853813102913560612460693608860879837695191062650023007884763184414650871779510991396738300900859655940699506553406093606342672351838080731 : Int) * 1099511627776 < ((1067586077684 : Int)+1) * 30645491174408036285526172613206678256624347270623253052824004735472668464386388846648746861376639916102288641429883089536941805931752230866746605568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14579570434675153155563499316423804680783255280884702309660332205235325101363391006017397462476776363940366245812776817278745127299981021670634292244380681669874490015743 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogP6) / ((1 : Rat) - (q11EdgeS003G029082P04LogY ^ 2))))) + ((q11EdgeS003G029082P04LogK : Rat) * L2.lo))) = N3.frac (1067586077684) 1099511627776 := root129_rdn_cert (1067586077684 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (30645491174408036285526172613206678256624347270623253052824004735472668464386388846648746861376639916102288641429883089536941805931752230866746605568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1067586077715 : Int)-1) * 30645491174408036285526172613206678256624347270623253052824004735472668464386388846648746861376639916102288641429883089536941805931752230866746605568000000000000000000000 < (29755665057138272209474012948915245004652758251909499817085737537168734665279456726386630457846842414352976855898485512140475589002944677601711309163316260434411338592549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26266771481079617408859692507252478645110381254257869356872506452289610600144410220606768610827087137375744358407349738068924004833718111121293024976755780244639815041023 rfl
  have hInt118 : (29755665057138272209474012948915245004652758251909499817085737537168734665279456726386630457846842414352976855898485512140475589002944677601711309163316260434411338592549 : Int) * 1099511627776 ≤ (1067586077715 : Int) * 30645491174408036285526172613206678256624347270623253052824004735472668464386388846648746861376639916102288641429883089536941805931752230866746605568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4378719693328418876666480105954199611513966016365383695951498283183057864241978626041978250549552778726544283022533351468017801098034119745453580591244219755360184958976 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogP6) / ((1 : Rat) - (q11EdgeS003G029082P04LogY ^ 2))))) + ((q11EdgeS003G029082P04LogUp - q11EdgeS003G029082P04LogDown) / q11EdgeS003G029082P04LogDown)) + ((q11EdgeS003G029082P04LogK : Rat) * L2.hi))) = N3.frac (1067586077715) 1099511627776 := root129_rup_cert (1067586077715 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G029082P04LogPositive.lo = N3.frac (266896519421) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G029082P04LogPositive.hi = N3.frac (1067586077715) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1067586077684 : Int) * 274877906944 = (266896519421 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogP6) / ((1 : Rat) - (q11EdgeS003G029082P04LogY ^ 2))))) + ((q11EdgeS003G029082P04LogK : Rat) * L2.lo))) = q11EdgeS003G029082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1067586077715 : Int) * 1099511627776 = (1067586077715 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082P04LogY * q11EdgeS003G029082P04LogP6) / ((1 : Rat) - (q11EdgeS003G029082P04LogY ^ 2))))) + ((q11EdgeS003G029082P04LogUp - q11EdgeS003G029082P04LogDown) / q11EdgeS003G029082P04LogDown)) + ((q11EdgeS003G029082P04LogK : Rat) * L2.hi))) = q11EdgeS003G029082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G029082P04LogValue : QI := ⟨((266896519421 : Rat) / 274877906944), ((1067586077715 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G029082P04LogValue_exact : logI q11EdgeS003G029082P04LogArgument = q11EdgeS003G029082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G029082P04LogArgument q11EdgeS003G029082P04LogK q11EdgeS003G029082P04LogPositive q11EdgeS003G029082P04LogValue q11EdgeS003G029082P04LogK_exact q11EdgeS003G029082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P04LogArgument = N3.frac (70508251733016821419191945874095639172614041) (26702731604872760189284668915924876025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26702731604872760189284668915924876025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26702731604872760189284668915924876024999999 rfl
  have hInt7 : (0 : Int) * 26702731604872760189284668915924876025000000 < (70508251733016821419191945874095639172614041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70508251733016821419191945874095639172614040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G029082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082P04LogPositive.lo = N3.frac (266896519421) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G029082P04LogPositive.hi = N3.frac (1067586077715) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G029082P04LogValue.lo = N3.frac (266896519421) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G029082P04LogValue.hi = N3.frac (1067586077715) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (266896519421 : Int) * 274877906944 = (266896519421 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G029082P04LogPositive.lo = q11EdgeS003G029082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1067586077715 : Int) * 1099511627776 = (1067586077715 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G029082P04LogPositive.hi = q11EdgeS003G029082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G029082P04AtanMagnitude : Rat := ((198323043350046132419 : Rat) / 51109697050000000000)
def q11EdgeS003G029082P04AtanReduced : Rat := ((51109697050000000000 : Rat) / 198323043350046132419)
def q11EdgeS003G029082P04AtanRatio : Rat := ((6115744849953867581 : Rat) / 844401870450184529676)
def q11EdgeS003G029082P04AtanDown : Rat := ((3981713453 : Rat) / 549755813888)
def q11EdgeS003G029082P04AtanUp : Rat := ((7963426907 : Rat) / 1099511627776)
def q11EdgeS003G029082P04AtanIndex : Nat := 1
theorem q11EdgeS003G029082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G029082P04AtanArgument = q11EdgeS003G029082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G029082P04AtanArgument = N3.frac (198323043350046132419) (51109697050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51109697050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51109697049999999999 rfl
  have hInt5 : (0 : Int) * 51109697050000000000 ≤ (198323043350046132419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198323043350046132419 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G029082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G029082P04AtanMagnitude = N3.frac (198323043350046132419) (51109697050000000000) := rfl
  have hInt8 : (51109697050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51109697050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (198323043350046132419 : Int) * 51109697050000000000 = (198323043350046132419 : Int) * 51109697050000000000 := rfl
  have hBridge11 : q11EdgeS003G029082P04AtanArgument = q11EdgeS003G029082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G029082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G029082P04AtanMagnitude = q11EdgeS003G029082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G029082P04AtanMagnitude = N3.frac (198323043350046132419) (51109697050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51109697050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51109697049999999999 rfl
  have hInt5 : (1 : Int) * 51109697050000000000 < (198323043350046132419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147213346300046132418 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G029082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (51109697050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (198323043350046132419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (198323043350046132419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 51109697050000000000 * (198323043350046132419 : Int) = (51109697050000000000 : Int) * 1 * (198323043350046132419 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G029082P04AtanMagnitude) = N3.frac (51109697050000000000) (198323043350046132419) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G029082P04AtanReduced = N3.frac (51109697050000000000) (198323043350046132419) := rfl
  have hInt14 : (198323043350046132419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (198323043350046132419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (51109697050000000000 : Int) * 198323043350046132419 = (51109697050000000000 : Int) * 198323043350046132419 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G029082P04AtanMagnitude) = q11EdgeS003G029082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G029082P04AtanIndex_exact : atIdx q11EdgeS003G029082P04AtanReduced = q11EdgeS003G029082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G029082P04AtanReduced = N3.frac (51109697050000000000) (198323043350046132419) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (198323043350046132419 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198323043350046132418 rfl
  have hInt12 : (1 : Int) * 198323043350046132419 ≤ (51109697050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210554533049953867581 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G029082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (198323043350046132419 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198323043350046132418 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (51109697050000000000 : Int) * 8 < (3 : Int) * 198323043350046132419 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186091553650138397256 rfl
  have hBridge25 : q11EdgeS003G029082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G029082P04AtanIndex]
theorem q11EdgeS003G029082P04AtanRatio_exact : (q11EdgeS003G029082P04AtanReduced - (q11EdgeS003G029082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G029082P04AtanReduced * ((q11EdgeS003G029082P04AtanIndex : Rat) / 4)) = q11EdgeS003G029082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G029082P04AtanReduced = N3.frac (51109697050000000000) (198323043350046132419) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G029082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G029082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G029082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G029082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (198323043350046132419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (793292173400184529676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((51109697050000000000 : Int) * 4 - (1 : Int) * 198323043350046132419) * (793292173400184529676 : Int) = (6115744849953867581 : Int) * 198323043350046132419 * 4 := rfl
  have hBridge16 : (q11EdgeS003G029082P04AtanReduced - ((q11EdgeS003G029082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (6115744849953867581) (793292173400184529676) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (198323043350046132419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (198323043350046132419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51109697050000000000 : Int) * (1 : Int) * (198323043350046132419 : Int) = (12777424262500000000 : Int) * 198323043350046132419 * 4 := rfl
  have hBridge22 : (q11EdgeS003G029082P04AtanReduced * ((q11EdgeS003G029082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (12777424262500000000) (198323043350046132419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (198323043350046132419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (198323043350046132419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 198323043350046132419 + (12777424262500000000 : Int) * 1) * (198323043350046132419 : Int) = (211100467612546132419 : Int) * 1 * 198323043350046132419 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G029082P04AtanReduced * ((q11EdgeS003G029082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (211100467612546132419) (198323043350046132419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (793292173400184529676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (198323043350046132419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (844401870450184529676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (211100467612546132419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6115744849953867581 : Int) * 198323043350046132419 * (844401870450184529676 : Int) = (6115744849953867581 : Int) * 793292173400184529676 * (211100467612546132419 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082P04AtanReduced - ((q11EdgeS003G029082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082P04AtanReduced * ((q11EdgeS003G029082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6115744849953867581) (844401870450184529676) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G029082P04AtanRatio = N3.frac (6115744849953867581) (844401870450184529676) := rfl
  have hInt35 : (844401870450184529676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (844401870450184529676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6115744849953867581 : Int) * 844401870450184529676 = (6115744849953867581 : Int) * 844401870450184529676 := rfl
  have hBridge38 : ((q11EdgeS003G029082P04AtanReduced - ((q11EdgeS003G029082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082P04AtanReduced * ((q11EdgeS003G029082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G029082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G029082P04AtanDown_exact : rdn q11EdgeS003G029082P04AtanRatio = q11EdgeS003G029082P04AtanDown := by
  have hBridge1 : q11EdgeS003G029082P04AtanRatio = N3.frac (6115744849953867581) (844401870450184529676) := rfl
  have hInt2 : 0 < (844401870450184529676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7963426906 : Int) * 844401870450184529676 ≤ (6115744849953867581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 415740006205251667400 rfl
  have hInt4 : (6115744849953867581 : Int) * 1099511627776 < ((7963426906 : Int)+1) * 844401870450184529676 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428661864244932862275 rfl
  have hBridge5 : (rdn q11EdgeS003G029082P04AtanRatio) = N3.frac (7963426906) 1099511627776 := root129_rdn_cert (7963426906 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082P04AtanDown = N3.frac (3981713453) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7963426906 : Int) * 549755813888 = (3981713453 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G029082P04AtanRatio) = q11EdgeS003G029082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G029082P04AtanUp_exact : rup q11EdgeS003G029082P04AtanRatio = q11EdgeS003G029082P04AtanUp := by
  have hBridge1 : q11EdgeS003G029082P04AtanRatio = N3.frac (6115744849953867581) (844401870450184529676) := rfl
  have hInt2 : 0 < (844401870450184529676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7963426907 : Int)-1) * 844401870450184529676 < (6115744849953867581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 415740006205251667399 rfl
  have hInt4 : (6115744849953867581 : Int) * 1099511627776 ≤ (7963426907 : Int) * 844401870450184529676 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 428661864244932862276 rfl
  have hBridge5 : (rup q11EdgeS003G029082P04AtanRatio) = N3.frac (7963426907) 1099511627776 := root129_rup_cert (7963426907 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082P04AtanUp = N3.frac (7963426907) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7963426907 : Int) * 1099511627776 = (7963426907 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G029082P04AtanRatio) = q11EdgeS003G029082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G029082P04AtanH0 : Rat := ((8737636113949914302625984764852465154591802103267532864586981349353908628553515343076649097144915728119329365952617869037 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G029082P04AtanH1 : Rat := ((9636669457247350086062827594794135199224878726041674503887078537715814797107754338617762127310747 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G029082P04AtanH2 : Rat := ((19130924058758830238640496148844861308204080040385471333042232783736484637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G029082P04AtanH3 : Rat := ((9042672444375703500130105860451877500925639356975 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G029082P04AtanH4 : Rat := ((3324403317562034019793103 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G029082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082P04AtanP1 : Rat := ((15854042021801183209 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G029082P04AtanP2 : Rat := ((251350648429037748965653145312383537681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G029082P04AtanP3 : Rat := ((3984923742400940027789321523991786195805529643459035998329 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G029082P04AtanP4 : Rat := ((63177148465697736622029885672526335801673110665558081089350788104096746857761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G029082P04AtanP5 : Rat := ((1001613166592744064033469540820933096925899991452137145378736799394865027072261861668942624535049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G029082P04AtanP6 : Rat := ((15879617232750713435872367135936684765211556060695123703454174985547873380132509378926732193236929980855901690792241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G029082P04AtanH6_exact : hsum (-q11EdgeS003G029082P04AtanDown ^ 2) 6 0 = q11EdgeS003G029082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G029082P04AtanDown = N3.frac (3981713453) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3981713453 : Int) * (3981713453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15854042021801183209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P04AtanDown ^ 2) = (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) := pow_two q11EdgeS003G029082P04AtanDown
  have hBridge8 : (q11EdgeS003G029082P04AtanDown ^ 2) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P04AtanDown ^ 2)) = N3.frac (-15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G029082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G029082P04AtanH5_exact : hsum (-q11EdgeS003G029082P04AtanDown ^ 2) 5 1 = q11EdgeS003G029082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G029082P04AtanDown = N3.frac (3981713453) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3981713453 : Int) * (3981713453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15854042021801183209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P04AtanDown ^ 2) = (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) := pow_two q11EdgeS003G029082P04AtanDown
  have hBridge8 : (q11EdgeS003G029082P04AtanDown ^ 2) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P04AtanDown ^ 2)) = N3.frac (-15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15854042021801183209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P04AtanDown ^ 2)) * q11EdgeS003G029082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082P04AtanDown ^ 2)) * q11EdgeS003G029082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082P04AtanDown ^ 2)) * q11EdgeS003G029082P04AtanH6)) = q11EdgeS003G029082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P04AtanDown ^ 2) 5 0 q11EdgeS003G029082P04AtanH6 q11EdgeS003G029082P04AtanH5 q11EdgeS003G029082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9b2b9d8f34f5748f : q11EdgeS003G029082P04AtanH4 = N3.frac (3324403317562034019793103) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G029082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P04AtanH4_exact : hsum (-q11EdgeS003G029082P04AtanDown ^ 2) 4 2 = q11EdgeS003G029082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G029082P04AtanDown = N3.frac (3981713453) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3981713453 : Int) * (3981713453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15854042021801183209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P04AtanDown ^ 2) = (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) := pow_two q11EdgeS003G029082P04AtanDown
  have hBridge8 : (q11EdgeS003G029082P04AtanDown ^ 2) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P04AtanDown ^ 2)) = N3.frac (-15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P04AtanH4 = N3.frac (3324403317562034019793103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9b2b9d8f34f5748f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15854042021801183209 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-15854042021801183209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P04AtanDown ^ 2)) * q11EdgeS003G029082P04AtanH5) = N3.frac (-15854042021801183209) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-15854042021801183209 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324403317562034019793103 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082P04AtanDown ^ 2)) * q11EdgeS003G029082P04AtanH5)) = N3.frac (3324403317562034019793103) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324403317562034019793103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324403317562034019793103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082P04AtanDown ^ 2)) * q11EdgeS003G029082P04AtanH5)) = q11EdgeS003G029082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P04AtanDown ^ 2) 4 1 q11EdgeS003G029082P04AtanH5 q11EdgeS003G029082P04AtanH4 q11EdgeS003G029082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fbf9cd14c632750c : q11EdgeS003G029082P04AtanH3 = N3.frac (9042672444375703500130105860451877500925639356975) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G029082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P04AtanH3_exact : hsum (-q11EdgeS003G029082P04AtanDown ^ 2) 3 3 = q11EdgeS003G029082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G029082P04AtanDown = N3.frac (3981713453) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3981713453 : Int) * (3981713453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15854042021801183209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P04AtanDown ^ 2) = (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) := pow_two q11EdgeS003G029082P04AtanDown
  have hBridge8 : (q11EdgeS003G029082P04AtanDown ^ 2) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P04AtanDown ^ 2)) = N3.frac (-15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P04AtanH3 = N3.frac (9042672444375703500130105860451877500925639356975) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fbf9cd14c632750c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P04AtanH4 = N3.frac (3324403317562034019793103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9b2b9d8f34f5748f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15854042021801183209 : Int) * (3324403317562034019793103 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-52705229894043750742005997160526170777607527 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P04AtanDown ^ 2)) * q11EdgeS003G029082P04AtanH4) = N3.frac (-52705229894043750742005997160526170777607527) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-52705229894043750742005997160526170777607527 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042672444375703500130105860451877500925639356975 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082P04AtanDown ^ 2)) * q11EdgeS003G029082P04AtanH4)) = N3.frac (9042672444375703500130105860451877500925639356975) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042672444375703500130105860451877500925639356975 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042672444375703500130105860451877500925639356975 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082P04AtanDown ^ 2)) * q11EdgeS003G029082P04AtanH4)) = q11EdgeS003G029082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P04AtanDown ^ 2) 3 2 q11EdgeS003G029082P04AtanH4 q11EdgeS003G029082P04AtanH3 q11EdgeS003G029082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_966d22b04bbb832d : q11EdgeS003G029082P04AtanH2 = N3.frac (19130924058758830238640496148844861308204080040385471333042232783736484637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G029082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P04AtanH2_exact : hsum (-q11EdgeS003G029082P04AtanDown ^ 2) 2 4 = q11EdgeS003G029082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G029082P04AtanDown = N3.frac (3981713453) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3981713453 : Int) * (3981713453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15854042021801183209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P04AtanDown ^ 2) = (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) := pow_two q11EdgeS003G029082P04AtanDown
  have hBridge8 : (q11EdgeS003G029082P04AtanDown ^ 2) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P04AtanDown ^ 2)) = N3.frac (-15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P04AtanH2 = N3.frac (19130924058758830238640496148844861308204080040385471333042232783736484637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_966d22b04bbb832d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P04AtanH3 = N3.frac (9042672444375703500130105860451877500925639356975) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fbf9cd14c632750c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15854042021801183209 : Int) * (9042672444375703500130105860451877500925639356975 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-143362908922516025729420277410649198078806094168039573656872927032775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P04AtanDown ^ 2)) * q11EdgeS003G029082P04AtanH3) = N3.frac (-143362908922516025729420277410649198078806094168039573656872927032775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-143362908922516025729420277410649198078806094168039573656872927032775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130924058758830238640496148844861308204080040385471333042232783736484637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082P04AtanDown ^ 2)) * q11EdgeS003G029082P04AtanH3)) = N3.frac (19130924058758830238640496148844861308204080040385471333042232783736484637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130924058758830238640496148844861308204080040385471333042232783736484637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130924058758830238640496148844861308204080040385471333042232783736484637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082P04AtanDown ^ 2)) * q11EdgeS003G029082P04AtanH3)) = q11EdgeS003G029082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P04AtanDown ^ 2) 2 3 q11EdgeS003G029082P04AtanH3 q11EdgeS003G029082P04AtanH2 q11EdgeS003G029082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aa435b69f17457d5 : q11EdgeS003G029082P04AtanH1 = N3.frac (9636669457247350086062827594794135199224878726041674503887078537715814797107754338617762127310747) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G029082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P04AtanH1_exact : hsum (-q11EdgeS003G029082P04AtanDown ^ 2) 1 5 = q11EdgeS003G029082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G029082P04AtanDown = N3.frac (3981713453) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3981713453 : Int) * (3981713453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15854042021801183209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P04AtanDown ^ 2) = (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) := pow_two q11EdgeS003G029082P04AtanDown
  have hBridge8 : (q11EdgeS003G029082P04AtanDown ^ 2) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P04AtanDown ^ 2)) = N3.frac (-15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P04AtanH1 = N3.frac (9636669457247350086062827594794135199224878726041674503887078537715814797107754338617762127310747) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_aa435b69f17457d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P04AtanH2 = N3.frac (19130924058758830238640496148844861308204080040385471333042232783736484637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_966d22b04bbb832d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15854042021801183209 : Int) * (19130924058758830238640496148844861308204080040385471333042232783736484637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-303302473943449742836743588023755330292068184629985522425591325840606316620017931148850860133 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P04AtanDown ^ 2)) * q11EdgeS003G029082P04AtanH2) = N3.frac (-303302473943449742836743588023755330292068184629985522425591325840606316620017931148850860133) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-303302473943449742836743588023755330292068184629985522425591325840606316620017931148850860133 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636669457247350086062827594794135199224878726041674503887078537715814797107754338617762127310747 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082P04AtanDown ^ 2)) * q11EdgeS003G029082P04AtanH2)) = N3.frac (9636669457247350086062827594794135199224878726041674503887078537715814797107754338617762127310747) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636669457247350086062827594794135199224878726041674503887078537715814797107754338617762127310747 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636669457247350086062827594794135199224878726041674503887078537715814797107754338617762127310747 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082P04AtanDown ^ 2)) * q11EdgeS003G029082P04AtanH2)) = q11EdgeS003G029082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P04AtanDown ^ 2) 1 4 q11EdgeS003G029082P04AtanH2 q11EdgeS003G029082P04AtanH1 q11EdgeS003G029082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ee9e4d163e9e4bfe : q11EdgeS003G029082P04AtanH0 = N3.frac (8737636113949914302625984764852465154591802103267532864586981349353908628553515343076649097144915728119329365952617869037) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G029082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P04AtanH0_exact : hsum (-q11EdgeS003G029082P04AtanDown ^ 2) 0 6 = q11EdgeS003G029082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G029082P04AtanDown = N3.frac (3981713453) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3981713453 : Int) * (3981713453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15854042021801183209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082P04AtanDown ^ 2) = (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) := pow_two q11EdgeS003G029082P04AtanDown
  have hBridge8 : (q11EdgeS003G029082P04AtanDown ^ 2) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082P04AtanDown ^ 2)) = N3.frac (-15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082P04AtanH0 = N3.frac (8737636113949914302625984764852465154591802103267532864586981349353908628553515343076649097144915728119329365952617869037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ee9e4d163e9e4bfe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082P04AtanH1 = N3.frac (9636669457247350086062827594794135199224878726041674503887078537715814797107754338617762127310747) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_aa435b69f17457d5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15854042021801183209 : Int) * (9636669457247350086062827594794135199224878726041674503887078537715814797107754338617762127310747 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-152780162525407489015167755382642822680877350884588497232195971622631493706082110578587538363164385948457177821647123 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082P04AtanDown ^ 2)) * q11EdgeS003G029082P04AtanH1) = N3.frac (-152780162525407489015167755382642822680877350884588497232195971622631493706082110578587538363164385948457177821647123) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-152780162525407489015167755382642822680877350884588497232195971622631493706082110578587538363164385948457177821647123 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737636113949914302625984764852465154591802103267532864586981349353908628553515343076649097144915728119329365952617869037 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082P04AtanDown ^ 2)) * q11EdgeS003G029082P04AtanH1)) = N3.frac (8737636113949914302625984764852465154591802103267532864586981349353908628553515343076649097144915728119329365952617869037) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737636113949914302625984764852465154591802103267532864586981349353908628553515343076649097144915728119329365952617869037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737636113949914302625984764852465154591802103267532864586981349353908628553515343076649097144915728119329365952617869037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082P04AtanDown ^ 2)) * q11EdgeS003G029082P04AtanH1)) = q11EdgeS003G029082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082P04AtanDown ^ 2) 0 5 q11EdgeS003G029082P04AtanH1 q11EdgeS003G029082P04AtanH0 q11EdgeS003G029082P04AtanH1_exact hBridge33
theorem q11EdgeS003G029082P04AtanP0_exact : (q11EdgeS003G029082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G029082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G029082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a5eb4973af9ee6c1 : q11EdgeS003G029082P04AtanP1 = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G029082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P04AtanP1_exact : (q11EdgeS003G029082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G029082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G029082P04AtanP1 = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a5eb4973af9ee6c1
  have hBridge2 : q11EdgeS003G029082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082P04AtanDown = N3.frac (3981713453) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3981713453 : Int) * (3981713453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15854042021801183209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P04AtanDown ^ 2) = (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) := pow_two q11EdgeS003G029082P04AtanDown
  have hBridge10 : (q11EdgeS003G029082P04AtanDown ^ 2) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15854042021801183209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15854042021801183209 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P04AtanP0 * (q11EdgeS003G029082P04AtanDown ^ 2)) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15854042021801183209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (15854042021801183209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P04AtanP0 * (q11EdgeS003G029082P04AtanDown ^ 2)) = q11EdgeS003G029082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P04AtanDown ^ 2) 0 q11EdgeS003G029082P04AtanP0 q11EdgeS003G029082P04AtanP1 q11EdgeS003G029082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b7ac924ed8a67de0 : q11EdgeS003G029082P04AtanP2 = N3.frac (251350648429037748965653145312383537681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G029082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P04AtanP2_exact : (q11EdgeS003G029082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G029082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G029082P04AtanP2 = N3.frac (251350648429037748965653145312383537681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b7ac924ed8a67de0
  have hBridge2 : q11EdgeS003G029082P04AtanP1 = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a5eb4973af9ee6c1
  have hBridge3 : q11EdgeS003G029082P04AtanDown = N3.frac (3981713453) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3981713453 : Int) * (3981713453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15854042021801183209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P04AtanDown ^ 2) = (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) := pow_two q11EdgeS003G029082P04AtanDown
  have hBridge10 : (q11EdgeS003G029082P04AtanDown ^ 2) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15854042021801183209 : Int) * (15854042021801183209 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (251350648429037748965653145312383537681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P04AtanP1 * (q11EdgeS003G029082P04AtanDown ^ 2)) = N3.frac (251350648429037748965653145312383537681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (251350648429037748965653145312383537681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (251350648429037748965653145312383537681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P04AtanP1 * (q11EdgeS003G029082P04AtanDown ^ 2)) = q11EdgeS003G029082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P04AtanDown ^ 2) 1 q11EdgeS003G029082P04AtanP1 q11EdgeS003G029082P04AtanP2 q11EdgeS003G029082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1a482247cb19c81f : q11EdgeS003G029082P04AtanP3 = N3.frac (3984923742400940027789321523991786195805529643459035998329) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G029082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P04AtanP3_exact : (q11EdgeS003G029082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G029082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G029082P04AtanP3 = N3.frac (3984923742400940027789321523991786195805529643459035998329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1a482247cb19c81f
  have hBridge2 : q11EdgeS003G029082P04AtanP2 = N3.frac (251350648429037748965653145312383537681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b7ac924ed8a67de0
  have hBridge3 : q11EdgeS003G029082P04AtanDown = N3.frac (3981713453) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3981713453 : Int) * (3981713453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15854042021801183209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P04AtanDown ^ 2) = (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) := pow_two q11EdgeS003G029082P04AtanDown
  have hBridge10 : (q11EdgeS003G029082P04AtanDown ^ 2) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (251350648429037748965653145312383537681 : Int) * (15854042021801183209 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3984923742400940027789321523991786195805529643459035998329 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P04AtanP2 * (q11EdgeS003G029082P04AtanDown ^ 2)) = N3.frac (3984923742400940027789321523991786195805529643459035998329) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3984923742400940027789321523991786195805529643459035998329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3984923742400940027789321523991786195805529643459035998329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P04AtanP2 * (q11EdgeS003G029082P04AtanDown ^ 2)) = q11EdgeS003G029082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P04AtanDown ^ 2) 2 q11EdgeS003G029082P04AtanP2 q11EdgeS003G029082P04AtanP3 q11EdgeS003G029082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_982b22d8842aa4ad : q11EdgeS003G029082P04AtanP4 = N3.frac (63177148465697736622029885672526335801673110665558081089350788104096746857761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G029082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P04AtanP4_exact : (q11EdgeS003G029082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G029082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G029082P04AtanP4 = N3.frac (63177148465697736622029885672526335801673110665558081089350788104096746857761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_982b22d8842aa4ad
  have hBridge2 : q11EdgeS003G029082P04AtanP3 = N3.frac (3984923742400940027789321523991786195805529643459035998329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1a482247cb19c81f
  have hBridge3 : q11EdgeS003G029082P04AtanDown = N3.frac (3981713453) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3981713453 : Int) * (3981713453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15854042021801183209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P04AtanDown ^ 2) = (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) := pow_two q11EdgeS003G029082P04AtanDown
  have hBridge10 : (q11EdgeS003G029082P04AtanDown ^ 2) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3984923742400940027789321523991786195805529643459035998329 : Int) * (15854042021801183209 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (63177148465697736622029885672526335801673110665558081089350788104096746857761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P04AtanP3 * (q11EdgeS003G029082P04AtanDown ^ 2)) = N3.frac (63177148465697736622029885672526335801673110665558081089350788104096746857761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63177148465697736622029885672526335801673110665558081089350788104096746857761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (63177148465697736622029885672526335801673110665558081089350788104096746857761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P04AtanP3 * (q11EdgeS003G029082P04AtanDown ^ 2)) = q11EdgeS003G029082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P04AtanDown ^ 2) 3 q11EdgeS003G029082P04AtanP3 q11EdgeS003G029082P04AtanP4 q11EdgeS003G029082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c99b52a8068cc5ac : q11EdgeS003G029082P04AtanP5 = N3.frac (1001613166592744064033469540820933096925899991452137145378736799394865027072261861668942624535049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G029082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P04AtanP5_exact : (q11EdgeS003G029082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G029082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G029082P04AtanP5 = N3.frac (1001613166592744064033469540820933096925899991452137145378736799394865027072261861668942624535049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c99b52a8068cc5ac
  have hBridge2 : q11EdgeS003G029082P04AtanP4 = N3.frac (63177148465697736622029885672526335801673110665558081089350788104096746857761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_982b22d8842aa4ad
  have hBridge3 : q11EdgeS003G029082P04AtanDown = N3.frac (3981713453) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3981713453 : Int) * (3981713453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15854042021801183209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P04AtanDown ^ 2) = (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) := pow_two q11EdgeS003G029082P04AtanDown
  have hBridge10 : (q11EdgeS003G029082P04AtanDown ^ 2) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63177148465697736622029885672526335801673110665558081089350788104096746857761 : Int) * (15854042021801183209 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1001613166592744064033469540820933096925899991452137145378736799394865027072261861668942624535049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P04AtanP4 * (q11EdgeS003G029082P04AtanDown ^ 2)) = N3.frac (1001613166592744064033469540820933096925899991452137145378736799394865027072261861668942624535049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1001613166592744064033469540820933096925899991452137145378736799394865027072261861668942624535049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1001613166592744064033469540820933096925899991452137145378736799394865027072261861668942624535049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P04AtanP4 * (q11EdgeS003G029082P04AtanDown ^ 2)) = q11EdgeS003G029082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P04AtanDown ^ 2) 4 q11EdgeS003G029082P04AtanP4 q11EdgeS003G029082P04AtanP5 q11EdgeS003G029082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_913e9e803b9cdd73 : q11EdgeS003G029082P04AtanP6 = N3.frac (15879617232750713435872367135936684765211556060695123703454174985547873380132509378926732193236929980855901690792241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G029082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P04AtanP6_exact : (q11EdgeS003G029082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G029082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G029082P04AtanP6 = N3.frac (15879617232750713435872367135936684765211556060695123703454174985547873380132509378926732193236929980855901690792241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_913e9e803b9cdd73
  have hBridge2 : q11EdgeS003G029082P04AtanP5 = N3.frac (1001613166592744064033469540820933096925899991452137145378736799394865027072261861668942624535049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c99b52a8068cc5ac
  have hBridge3 : q11EdgeS003G029082P04AtanDown = N3.frac (3981713453) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3981713453 : Int) * (3981713453 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15854042021801183209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082P04AtanDown ^ 2) = (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanDown) := pow_two q11EdgeS003G029082P04AtanDown
  have hBridge10 : (q11EdgeS003G029082P04AtanDown ^ 2) = N3.frac (15854042021801183209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1001613166592744064033469540820933096925899991452137145378736799394865027072261861668942624535049 : Int) * (15854042021801183209 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (15879617232750713435872367135936684765211556060695123703454174985547873380132509378926732193236929980855901690792241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082P04AtanP5 * (q11EdgeS003G029082P04AtanDown ^ 2)) = N3.frac (15879617232750713435872367135936684765211556060695123703454174985547873380132509378926732193236929980855901690792241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15879617232750713435872367135936684765211556060695123703454174985547873380132509378926732193236929980855901690792241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (15879617232750713435872367135936684765211556060695123703454174985547873380132509378926732193236929980855901690792241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082P04AtanP5 * (q11EdgeS003G029082P04AtanDown ^ 2)) = q11EdgeS003G029082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082P04AtanDown ^ 2) 5 q11EdgeS003G029082P04AtanP5 q11EdgeS003G029082P04AtanP6 q11EdgeS003G029082P04AtanP5_exact hBridge19
def q11EdgeS003G029082P04AtanSeries : QI := ⟨((136693218973787026898870271984679039631305639928172599964263838016215956171554877516237400891122823034852696146883405142945381021631283884717743180562468347 : Rat) / (45045 * 2 ^ 507)), ((136693218990952452124576311248848701791931209591374249649453596964248826132704261840714872218086126070686714124745808159160890948522712345615705124205588997 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G029082P04AtanShifted : QI := ⟨((453979373014620494377742645202600415797644990432740643083240659019064945874610087661203676454955510142948961069383049289117008345338253187059180871940517427380007478689547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((453979373016257516898137276447921325303252601794812924525974329352433189325001070136628004317016031817959789537030641196855131546960459872215256437454808139517450924130549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G029082P04AtanPositive : QI := ⟨((2373336664393471112248953620508304072271141052249611704122436599196470271879186143316570963908067873392816190199035410366893551980838868180409715727903461409247798066609931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2373336664395108134778347878214359949460754042633510108844686788143364507360965972207760083448537120978759446725082682008448917045652355590578620353544058733329039334637813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G029082P04AtanValue : QI := ⟨((1449788649847 : Rat) / 1099511627776), ((1449788649849 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_73a5fea72e3f8df7 : q11EdgeS003G029082P04AtanSeries.lo = N3.frac (136693218973787026898870271984679039631305639928172599964263838016215956171554877516237400891122823034852696146883405142945381021631283884717743180562468347) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa443383e75371ab : q11EdgeS003G029082P04AtanSeries.hi = N3.frac (136693218990952452124576311248848701791931209591374249649453596964248826132704261840714872218086126070686714124745808159160890948522712345615705124205588997) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P04AtanSeries_exact : atser q11EdgeS003G029082P04AtanRatio = q11EdgeS003G029082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G029082P04AtanRatio q11EdgeS003G029082P04AtanDown q11EdgeS003G029082P04AtanUp q11EdgeS003G029082P04AtanH0 q11EdgeS003G029082P04AtanP6 q11EdgeS003G029082P04AtanSeries
    q11EdgeS003G029082P04AtanDown_exact q11EdgeS003G029082P04AtanUp_exact q11EdgeS003G029082P04AtanH0_exact q11EdgeS003G029082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P04AtanDown = N3.frac (3981713453) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G029082P04AtanUp = N3.frac (7963426907) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G029082P04AtanH0 = N3.frac (8737636113949914302625984764852465154591802103267532864586981349353908628553515343076649097144915728119329365952617869037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ee9e4d163e9e4bfe
  have hBridge7 : q11EdgeS003G029082P04AtanP6 = N3.frac (15879617232750713435872367135936684765211556060695123703454174985547873380132509378926732193236929980855901690792241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_913e9e803b9cdd73
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (3981713453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3981713453 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G029082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3981713453 : Int) * (8737636113949914302625984764852465154591802103267532864586981349353908628553515343076649097144915728119329365952617869037 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (34790763262333014746962996765586102066251903158094030865045610927382550844444311971970204120262214845204024125751498729712815054761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanH0) = N3.frac (34790763262333014746962996765586102066251903158094030865045610927382550844444311971970204120262214845204024125751498729712815054761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3981713453 : Int) * (15879617232750713435872367135936684765211556060695123703454174985547873380132509378926732193236929980855901690792241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (63228085564134147882960857016114177485862999157933458581542671108972048013214195516721244275139679721192976216672912217718173 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanP6) = N3.frac (63228085564134147882960857016114177485862999157933458581542671108972048013214195516721244275139679721192976216672912217718173) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (63228085564134147882960857016114177485862999157933458581542671108972048013214195516721244275139679721192976216672912217718173 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (63228085564134147882960857016114177485862999157933458581542671108972048013214195516721244275139679721192976216672912217718173 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanP6) / (13 : Rat)) = N3.frac (63228085564134147882960857016114177485862999157933458581542671108972048013214195516721244275139679721192976216672912217718173) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((34790763262333014746962996765586102066251903158094030865045610927382550844444311971970204120262214845204024125751498729712815054761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (63228085564134147882960857016114177485862999157933458581542671108972048013214195516721244275139679721192976216672912217718173 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (136693218973787026898870271984679039631305639928172599964263838016215956171554877516237400891122823034852696146883405142945381021631283884717743180562468347 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanH0) - ((q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanP6) / (13 : Rat))) = N3.frac (136693218973787026898870271984679039631305639928172599964263838016215956171554877516237400891122823034852696146883405142945381021631283884717743180562468347) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((34790763262333014746962996765586102066251903158094030865045610927382550844444311971970204120262214845204024125751498729712815054761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (63228085564134147882960857016114177485862999157933458581542671108972048013214195516721244275139679721192976216672912217718173 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (136693218973787026898870272422849672590755284757091339085935087993246540336033745486328111676299115766427071077761627969663361489498609066261024849349407237 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanH0) + ((q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanP6) / (13 : Rat))) = N3.frac (136693218973787026898870272422849672590755284757091339085935087993246540336033745486328111676299115766427071077761627969663361489498609066261024849349407237) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7963426907 : Int) * 549755813888 - (3981713453 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G029082P04AtanUp - q11EdgeS003G029082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((136693218973787026898870272422849672590755284757091339085935087993246540336033745486328111676299115766427071077761627969663361489498609066261024849349407237 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (136693218990952452124576311248848701791931209591374249649453596964248826132704261840714872218086126070686714124745808159160890948522712345615705124205588997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanH0) + ((q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G029082P04AtanUp - q11EdgeS003G029082P04AtanDown)) = N3.frac (136693218990952452124576311248848701791931209591374249649453596964248826132704261840714872218086126070686714124745808159160890948522712345615705124205588997) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G029082P04AtanSeries.lo = N3.frac (136693218973787026898870271984679039631305639928172599964263838016215956171554877516237400891122823034852696146883405142945381021631283884717743180562468347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73a5fea72e3f8df7
  have hBridge52 : q11EdgeS003G029082P04AtanSeries.hi = N3.frac (136693218990952452124576311248848701791931209591374249649453596964248826132704261840714872218086126070686714124745808159160890948522712345615705124205588997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa443383e75371ab
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (136693218973787026898870271984679039631305639928172599964263838016215956171554877516237400891122823034852696146883405142945381021631283884717743180562468347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (136693218973787026898870271984679039631305639928172599964263838016215956171554877516237400891122823034852696146883405142945381021631283884717743180562468347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanH0) - ((q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanP6) / (13 : Rat))) = q11EdgeS003G029082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (136693218990952452124576311248848701791931209591374249649453596964248826132704261840714872218086126070686714124745808159160890948522712345615705124205588997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (136693218990952452124576311248848701791931209591374249649453596964248826132704261840714872218086126070686714124745808159160890948522712345615705124205588997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanH0) + ((q11EdgeS003G029082P04AtanDown * q11EdgeS003G029082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G029082P04AtanUp - q11EdgeS003G029082P04AtanDown)) = q11EdgeS003G029082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6c2ace242db868a9 : q11EdgeS003G029082P04AtanShifted.lo = N3.frac (453979373014620494377742645202600415797644990432740643083240659019064945874610087661203676454955510142948961069383049289117008345338253187059180871940517427380007478689547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97de4742ac4e1a3e : q11EdgeS003G029082P04AtanShifted.hi = N3.frac (453979373016257516898137276447921325303252601794812924525974329352433189325001070136628004317016031817959789537030641196855131546960459872215256437454808139517450924130549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P04AtanShifted_exact : atanS q11EdgeS003G029082P04AtanReduced = q11EdgeS003G029082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G029082P04AtanReduced q11EdgeS003G029082P04AtanRatio q11EdgeS003G029082P04AtanIndex q11EdgeS003G029082P04AtanSeries q11EdgeS003G029082P04AtanShifted
    q11EdgeS003G029082P04AtanIndex_exact q11EdgeS003G029082P04AtanRatio_exact q11EdgeS003G029082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G029082P04AtanSeries.lo = N3.frac (136693218973787026898870271984679039631305639928172599964263838016215956171554877516237400891122823034852696146883405142945381021631283884717743180562468347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73a5fea72e3f8df7
  have hBridge9 : q11EdgeS003G029082P04AtanSeries.hi = N3.frac (136693218990952452124576311248848701791931209591374249649453596964248826132704261840714872218086126070686714124745808159160890948522712345615705124205588997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa443383e75371ab
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (136693218973787026898870271984679039631305639928172599964263838016215956171554877516237400891122823034852696146883405142945381021631283884717743180562468347 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (453979373014620494377742645202600415797644990432740643083240659019064945874610087661203676454955510142948961069383049289117008345338253187059180871940517427380007478689547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G029082P04AtanSeries.lo) = N3.frac (453979373014620494377742645202600415797644990432740643083240659019064945874610087661203676454955510142948961069383049289117008345338253187059180871940517427380007478689547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (136693218990952452124576311248848701791931209591374249649453596964248826132704261840714872218086126070686714124745808159160890948522712345615705124205588997 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (453979373016257516898137276447921325303252601794812924525974329352433189325001070136628004317016031817959789537030641196855131546960459872215256437454808139517450924130549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G029082P04AtanSeries.hi) = N3.frac (453979373016257516898137276447921325303252601794812924525974329352433189325001070136628004317016031817959789537030641196855131546960459872215256437454808139517450924130549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G029082P04AtanShifted.lo = N3.frac (453979373014620494377742645202600415797644990432740643083240659019064945874610087661203676454955510142948961069383049289117008345338253187059180871940517427380007478689547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c2ace242db868a9
  have hBridge21 : q11EdgeS003G029082P04AtanShifted.hi = N3.frac (453979373016257516898137276447921325303252601794812924525974329352433189325001070136628004317016031817959789537030641196855131546960459872215256437454808139517450924130549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97de4742ac4e1a3e
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (453979373014620494377742645202600415797644990432740643083240659019064945874610087661203676454955510142948961069383049289117008345338253187059180871940517427380007478689547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (453979373014620494377742645202600415797644990432740643083240659019064945874610087661203676454955510142948961069383049289117008345338253187059180871940517427380007478689547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G029082P04AtanSeries.lo) = q11EdgeS003G029082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (453979373016257516898137276447921325303252601794812924525974329352433189325001070136628004317016031817959789537030641196855131546960459872215256437454808139517450924130549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (453979373016257516898137276447921325303252601794812924525974329352433189325001070136628004317016031817959789537030641196855131546960459872215256437454808139517450924130549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G029082P04AtanSeries.hi) = q11EdgeS003G029082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G029082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_35c4b1e82986f222 : q11EdgeS003G029082P04AtanPositive.lo = N3.frac (2373336664393471112248953620508304072271141052249611704122436599196470271879186143316570963908067873392816190199035410366893551980838868180409715727903461409247798066609931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1c00f70bd413b18 : q11EdgeS003G029082P04AtanPositive.hi = N3.frac (2373336664395108134778347878214359949460754042633510108844686788143364507360965972207760083448537120978759446725082682008448917045652355590578620353544058733329039334637813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G029082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082P04AtanPositive_exact : atanP q11EdgeS003G029082P04AtanMagnitude = q11EdgeS003G029082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G029082P04AtanMagnitude q11EdgeS003G029082P04AtanReduced q11EdgeS003G029082P04AtanShifted q11EdgeS003G029082P04AtanPositive
    q11EdgeS003G029082P04AtanReduced_exact q11EdgeS003G029082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P04AtanMagnitude = N3.frac (198323043350046132419) (51109697050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51109697050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51109697049999999999 rfl
  have hInt7 : (1 : Int) * 51109697050000000000 < (198323043350046132419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147213346300046132418 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G029082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G029082P04AtanShifted.lo = N3.frac (453979373014620494377742645202600415797644990432740643083240659019064945874610087661203676454955510142948961069383049289117008345338253187059180871940517427380007478689547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c2ace242db868a9
  have hBridge24 : q11EdgeS003G029082P04AtanShifted.hi = N3.frac (453979373016257516898137276447921325303252601794812924525974329352433189325001070136628004317016031817959789537030641196855131546960459872215256437454808139517450924130549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97de4742ac4e1a3e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (453979373016257516898137276447921325303252601794812924525974329352433189325001070136628004317016031817959789537030641196855131546960459872215256437454808139517450924130549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2373336664393471112248953620508304072271141052249611704122436599196470271879186143316570963908067873392816190199035410366893551980838868180409715727903461409247798066609931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082P04AtanShifted.hi) = N3.frac (2373336664393471112248953620508304072271141052249611704122436599196470271879186143316570963908067873392816190199035410366893551980838868180409715727903461409247798066609931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (453979373014620494377742645202600415797644990432740643083240659019064945874610087661203676454955510142948961069383049289117008345338253187059180871940517427380007478689547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2373336664395108134778347878214359949460754042633510108844686788143364507360965972207760083448537120978759446725082682008448917045652355590578620353544058733329039334637813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082P04AtanShifted.lo) = N3.frac (2373336664395108134778347878214359949460754042633510108844686788143364507360965972207760083448537120978759446725082682008448917045652355590578620353544058733329039334637813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G029082P04AtanPositive.lo = N3.frac (2373336664393471112248953620508304072271141052249611704122436599196470271879186143316570963908067873392816190199035410366893551980838868180409715727903461409247798066609931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35c4b1e82986f222
  have hBridge46 : q11EdgeS003G029082P04AtanPositive.hi = N3.frac (2373336664395108134778347878214359949460754042633510108844686788143364507360965972207760083448537120978759446725082682008448917045652355590578620353544058733329039334637813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1c00f70bd413b18
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2373336664393471112248953620508304072271141052249611704122436599196470271879186143316570963908067873392816190199035410366893551980838868180409715727903461409247798066609931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2373336664393471112248953620508304072271141052249611704122436599196470271879186143316570963908067873392816190199035410366893551980838868180409715727903461409247798066609931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082P04AtanShifted.hi) = q11EdgeS003G029082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2373336664395108134778347878214359949460754042633510108844686788143364507360965972207760083448537120978759446725082682008448917045652355590578620353544058733329039334637813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2373336664395108134778347878214359949460754042633510108844686788143364507360965972207760083448537120978759446725082682008448917045652355590578620353544058733329039334637813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082P04AtanShifted.lo) = q11EdgeS003G029082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G029082P04AtanValue_exact : atanI q11EdgeS003G029082P04AtanArgument = q11EdgeS003G029082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G029082P04AtanArgument q11EdgeS003G029082P04AtanMagnitude q11EdgeS003G029082P04AtanPositive q11EdgeS003G029082P04AtanValue
    q11EdgeS003G029082P04AtanMagnitude_exact q11EdgeS003G029082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P04AtanArgument = N3.frac (198323043350046132419) (51109697050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51109697050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51109697049999999999 rfl
  have hInt7 : (0 : Int) * 51109697050000000000 ≤ (198323043350046132419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198323043350046132419 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G029082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082P04AtanPositive.lo = N3.frac (2373336664393471112248953620508304072271141052249611704122436599196470271879186143316570963908067873392816190199035410366893551980838868180409715727903461409247798066609931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35c4b1e82986f222
  have hBridge10 : q11EdgeS003G029082P04AtanPositive.hi = N3.frac (2373336664395108134778347878214359949460754042633510108844686788143364507360965972207760083448537120978759446725082682008448917045652355590578620353544058733329039334637813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1c00f70bd413b18
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1449788649847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2373336664393471112248953620508304072271141052249611704122436599196470271879186143316570963908067873392816190199035410366893551980838868180409715727903461409247798066609931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 470850796613209610055424267125981260329555617898256912572213595595682885264553473830784135604523493401527673746329752105803871662255883838324346625373351962030907857043456 rfl
  have hInt13 : (2373336664393471112248953620508304072271141052249611704122436599196470271879186143316570963908067873392816190199035410366893551980838868180409715727903461409247798066609931 : Int) * 1099511627776 < ((1449788649847 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1329074495533783926745651537239243395573748104806941493705555687557275450417191708355701476075412453361920698891926392896761940363005438550435217892002648037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G029082P04AtanPositive.lo) = N3.frac (1449788649847) 1099511627776 := root129_rdn_cert (1449788649847 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1449788649849 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2373336664395108134778347878214359949460754042633510108844686788143364507360965972207760083448537120978759446725082682008448917045652355590578620353544058733329039334637813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 470850810466481170907077724323683860901422011964008920817688386725519803376910301845890044015015985962649886838256653942239343831089461486553852657512742237953751030693887 rfl
  have hInt17 : (2373336664395108134778347878214359949460754042633510108844686788143364507360965972207760083448537120978759446725082682008448917045652355590578620353544058733329039334637813 : Int) * 1099511627776 ≤ (1449788649849 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1329074481680512365893998080041540795001881710741189485460080896427438532304834880340595567664919960800798485799999491060326468194171860902205711859863257762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G029082P04AtanPositive.hi) = N3.frac (1449788649849) 1099511627776 := root129_rup_cert (1449788649849 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G029082P04AtanValue.lo = N3.frac (1449788649847) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G029082P04AtanValue.hi = N3.frac (1449788649849) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1449788649847 : Int) * 1099511627776 = (1449788649847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G029082P04AtanPositive.lo) = q11EdgeS003G029082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1449788649849 : Int) * 1099511627776 = (1449788649849 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G029082P04AtanPositive.hi) = q11EdgeS003G029082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G029082P04 : EV := ⟨⟨((-302269416703 : Rat) / 1099511627776), ((-302269416677 : Rat) / 1099511627776)⟩, ⟨((266896519421 : Rat) / 549755813888), ((1067586077715 : Rat) / 2199023255552)⟩, ⟨((1449788649847 : Rat) / 1099511627776), ((1449788649849 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G029082P04AtU_exact : edge q11EdgeS003G029082P04U q11EdgeS003G029082Y = q11EdgeS003G029082P04 := by
  refine q11Edge082_exact q11EdgeS003G029082P04U q11EdgeS003G029082Y q11EdgeS003G029082P04LogArgument q11EdgeS003G029082P04AtanArgument q11EdgeS003G029082P04LogValue q11EdgeS003G029082P04AtanValue q11EdgeS003G029082P04
    q11EdgeS003G029082P04LogArgument_exact q11EdgeS003G029082P04AtanArgument_exact q11EdgeS003G029082P04LogValue_exact q11EdgeS003G029082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082P04U = N3.frac (8131244777351891429179) (5167468587700631605000) := rfl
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
  have hInt18 : (0 : Int) * 5167468587700631605000 ≤ (8131244777351891429179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8131244777351891429179 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G029082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1033493717540126321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033493717540126320 rfl
  have hInt22 : (0 : Int) * 1033493717540126321 ≤ (419099515810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419099515810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G029082P04LogValue.lo = N3.frac (266896519421) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G029082P04LogValue.hi = N3.frac (1067586077715) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (266896519421 : Int) * (549755813888 : Int) = (266896519421 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P04LogValue.lo) = N3.frac (266896519421) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1067586077715 : Int) * (2199023255552 : Int) = (1067586077715 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P04LogValue.hi) = N3.frac (1067586077715) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G029082P04AtanValue.lo = N3.frac (1449788649847) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G029082P04AtanValue.hi = N3.frac (1449788649849) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((266896519421 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-282859294467 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P04LogValue.lo) - (1 : Rat)) = N3.frac (-282859294467) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8131244777351891429179 : Int) * (-282859294467 : Int) * (2840845899172034634498430730240000 : Int) = (-2299998160860234510245556237052593 : Int) * 5167468587700631605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2299998160860234510245556237052593) (2840845899172034634498430730240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (419099515810000000 : Int) * (1449788649847 : Int) * (8877643434912608232807596032 : Int) = (4746919696700869770164609375 : Int) * 1033493717540126321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G029082Y * q11EdgeS003G029082P04AtanValue.lo) = N3.frac (4746919696700869770164609375) (8877643434912608232807596032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2299998160860234510245556237052593 : Int) * 8877643434912608232807596032 + (4746919696700869770164609375 : Int) * 2840845899172034634498430730240000) * (2840845899172034634498430730240000 : Int) = (-780983857915956183792881237052593 : Int) * 2840845899172034634498430730240000 * 8877643434912608232807596032 := rfl
  have hBridge57 : ((q11EdgeS003G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P04AtanValue.lo)) = N3.frac (-780983857915956183792881237052593) (2840845899172034634498430730240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1067586077715 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1131437177837 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1131437177837) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8131244777351891429179 : Int) * (-1131437177837 : Int) * (11363383596688138537993722920960000 : Int) = (-9199992643188869452884316313905823 : Int) * 5167468587700631605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9199992643188869452884316313905823) (11363383596688138537993722920960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (419099515810000000 : Int) * (1449788649849 : Int) * (8877643434912608232807596032 : Int) = (4746919696707418200099140625 : Int) * 1033493717540126321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G029082Y * q11EdgeS003G029082P04AtanValue.hi) = N3.frac (4746919696707418200099140625) (8877643434912608232807596032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8877643434912608232807596032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11363383596688138537993722920960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9199992643188869452884316313905823 : Int) * 8877643434912608232807596032 + (4746919696707418200099140625 : Int) * 11363383596688138537993722920960000) * (11363383596688138537993722920960000 : Int) = (-3123935431403374156757416313905823 : Int) * 11363383596688138537993722920960000 * 8877643434912608232807596032 := rfl
  have hBridge77 : ((q11EdgeS003G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P04AtanValue.hi)) = N3.frac (-3123935431403374156757416313905823) (11363383596688138537993722920960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2840845899172034634498430730240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-302269416703 : Int) * 2840845899172034634498430730240000 ≤ (-780983857915956183792881237052593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1887172973950579205750089247096832 rfl
  have hInt80 : (-780983857915956183792881237052593 : Int) * 1099511627776 < ((-302269416703 : Int)+1) * 2840845899172034634498430730240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 953672925221455428748341483143167 rfl
  have hBridge81 : (rdn ((q11EdgeS003G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P04AtanValue.lo))) = N3.frac (-302269416703) 1099511627776 := root129_rdn_cert (-302269416703 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11363383596688138537993722920960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-302269416677 : Int)-1) * 11363383596688138537993722920960000 < (-3123935431403374156757416313905823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9832541405896166481448268675940351 rfl
  have hInt84 : (-3123935431403374156757416313905823 : Int) * 1099511627776 ≤ (-302269416677 : Int) * 11363383596688138537993722920960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1530842190791972056545454245019648 rfl
  have hBridge85 : (rup ((q11EdgeS003G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P04AtanValue.hi))) = N3.frac (-302269416677) 1099511627776 := root129_rup_cert (-302269416677 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G029082P04.g.lo = N3.frac (-302269416703) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-302269416703 : Int) * 1099511627776 = (-302269416703 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P04AtanValue.lo))) = q11EdgeS003G029082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G029082P04.g.hi = N3.frac (-302269416677) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-302269416677 : Int) * 1099511627776 = (-302269416677 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082P04AtanValue.hi))) = q11EdgeS003G029082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G029082P04.l.lo = N3.frac (266896519421) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (266896519421 : Int) * 549755813888 = (266896519421 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P04LogValue.lo) = q11EdgeS003G029082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G029082P04.l.hi = N3.frac (1067586077715) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1067586077715 : Int) * 2199023255552 = (1067586077715 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082P04LogValue.hi) = q11EdgeS003G029082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G029082P04.a.lo = N3.frac (1449788649847) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1449788649847 : Int) * 1099511627776 = (1449788649847 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G029082P04AtanValue.lo = q11EdgeS003G029082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G029082P04.a.hi = N3.frac (1449788649849) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1449788649849 : Int) * 1099511627776 = (1449788649849 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G029082P04AtanValue.hi = q11EdgeS003G029082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G029082P04_exact : edge (q11EdgeS003G029082X - pinnedEdge 4) q11EdgeS003G029082Y = q11EdgeS003G029082P04 := by
  rw [q11EdgeS003G029082P04U_exact]
  exact q11EdgeS003G029082P04AtU_exact

end Li2Lean.P0.Q11Data
end
