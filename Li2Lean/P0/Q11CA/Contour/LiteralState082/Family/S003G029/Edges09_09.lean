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
def q11EdgeS003G029082F00U : Rat := ((14590580511977680935429 : Rat) / 5167468587700631605000)
def q11EdgeS003G029082F00LogArgument : Rat := ((217276149780307296925751593659939324467414041 : Rat) / 26702731604872760189284668915924876025000000)
def q11EdgeS003G029082F00AtanArgument : Rat := ((14590580511977680935429 : Rat) / 2095497579050000000000)
theorem q11EdgeS003G029082F00U_exact : q11EdgeS003G029082X + frequencyEdge 0 = q11EdgeS003G029082F00U := by
  have hBridge1 : q11EdgeS003G029082X = N3.frac (12006846218127365132929) (5167468587700631605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12006846218127365132929 : Int) * 2 + (1 : Int) * 5167468587700631605000) * (5167468587700631605000 : Int) = (14590580511977680935429 : Int) * 5167468587700631605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G029082X + frequencyEdge 0) = N3.frac (14590580511977680935429) (5167468587700631605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G029082F00U = N3.frac (14590580511977680935429) (5167468587700631605000) := rfl
  have hInt9 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14590580511977680935429 : Int) * 5167468587700631605000 = (14590580511977680935429 : Int) * 5167468587700631605000 := rfl
  have hBridge12 : (q11EdgeS003G029082X + frequencyEdge 0) = q11EdgeS003G029082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G029082F00LogArgument_exact : q11EdgeS003G029082F00U ^ 2 + q11EdgeS003G029082Y ^ 2 = q11EdgeS003G029082F00LogArgument := by
  have hBridge1 : q11EdgeS003G029082F00U = N3.frac (14590580511977680935429) (5167468587700631605000) := rfl
  have hInt2 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14590580511977680935429 : Int) * (14590580511977680935429 : Int) * (26702731604872760189284668915924876025000000 : Int) = (212885039676502885926849093659939324467414041 : Int) * 5167468587700631605000 * 5167468587700631605000 := rfl
  have hBridge6 : (q11EdgeS003G029082F00U * q11EdgeS003G029082F00U) = N3.frac (212885039676502885926849093659939324467414041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F00U ^ 2) = (q11EdgeS003G029082F00U * q11EdgeS003G029082F00U) := pow_two q11EdgeS003G029082F00U
  have hBridge8 : (q11EdgeS003G029082F00U ^ 2) = N3.frac (212885039676502885926849093659939324467414041) (26702731604872760189284668915924876025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((212885039676502885926849093659939324467414041 : Int) * 1068109264194910407571386756636995041 + (175644404152176439956100000000000000 : Int) * 26702731604872760189284668915924876025000000) * (26702731604872760189284668915924876025000000 : Int) = (217276149780307296925751593659939324467414041 : Int) * 26702731604872760189284668915924876025000000 * 1068109264194910407571386756636995041 := rfl
  have hBridge21 : ((q11EdgeS003G029082F00U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = N3.frac (217276149780307296925751593659939324467414041) (26702731604872760189284668915924876025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G029082F00LogArgument = N3.frac (217276149780307296925751593659939324467414041) (26702731604872760189284668915924876025000000) := rfl
  have hInt23 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (217276149780307296925751593659939324467414041 : Int) * 26702731604872760189284668915924876025000000 = (217276149780307296925751593659939324467414041 : Int) * 26702731604872760189284668915924876025000000 := rfl
  have hBridge26 : ((q11EdgeS003G029082F00U ^ 2) + (q11EdgeS003G029082Y ^ 2)) = q11EdgeS003G029082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G029082F00AtanArgument_exact : q11EdgeS003G029082F00U / q11EdgeS003G029082Y = q11EdgeS003G029082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G029082F00U = N3.frac (14590580511977680935429) (5167468587700631605000) := rfl
  have hBridge2 : q11EdgeS003G029082Y = N3.frac (419099515810000000) (1033493717540126321) := rfl
  have hInt3 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (419099515810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14590580511977680935429 : Int) * 1033493717540126321 * (2095497579050000000000 : Int) = (14590580511977680935429 : Int) * 5167468587700631605000 * (419099515810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G029082F00U / q11EdgeS003G029082Y) = N3.frac (14590580511977680935429) (2095497579050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G029082F00AtanArgument = N3.frac (14590580511977680935429) (2095497579050000000000) := rfl
  have hInt10 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14590580511977680935429 : Int) * 2095497579050000000000 = (14590580511977680935429 : Int) * 2095497579050000000000 := rfl
  have hBridge13 : (q11EdgeS003G029082F00U / q11EdgeS003G029082Y) = q11EdgeS003G029082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G029082F00LogK : Int := 3
def q11EdgeS003G029082F00LogDown : Rat := ((559160146649 : Rat) / 549755813888)
def q11EdgeS003G029082F00LogUp : Rat := ((1118320293299 : Rat) / 1099511627776)
def q11EdgeS003G029082F00LogY : Rat := ((9404332761 : Rat) / 1108915960537)
theorem q11EdgeS003G029082F00LogK_exact : logRed q11EdgeS003G029082F00LogArgument = q11EdgeS003G029082F00LogK := by
  have hBridge1 : q11EdgeS003G029082F00LogArgument = N3.frac (217276149780307296925751593659939324467414041) (26702731604872760189284668915924876025000000) := rfl
  have hInt2 : (26702731604872760189284668915924876025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9522511644982185181909825247030106070396439 : Int) * 217276149780307296925751593659939324467414041 + (77483258906827058555801417965740004725575601 : Int) * 26702731604872760189284668915924876025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G029082F00LogArgument.num = (217276149780307296925751593659939324467414041 : Int) ∧ q11EdgeS003G029082F00LogArgument.den = (26702731604872760189284668915924876025000000 : Nat) := N3.canonical hInt2 (-9522511644982185181909825247030106070396439) (77483258906827058555801417965740004725575601) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 217276149780307296925751593659939324467414041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (217276149780307296925751593659939324467414041 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 217276149780307296925751593659939324467414041 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26702731604872760189284668915924876025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26702731604872760189284668915924876025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26702731604872760189284668915924876025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (213621852838982081514277351327399008200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (217276149780307296925751593659939324467414041 : Int) * 1 * (213621852838982081514277351327399008200000000 : Int) = (217276149780307296925751593659939324467414041 : Int) * 26702731604872760189284668915924876025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G029082F00LogArgument / pow2z (3 : Int)) = N3.frac (217276149780307296925751593659939324467414041) (213621852838982081514277351327399008200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (213621852838982081514277351327399008200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213621852838982081514277351327399008199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (217276149780307296925751593659939324467414041 : Int) * 3 ≤ (4 : Int) * 213621852838982081514277351327399008200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202658962015006435279854624329778059397757877 rfl
  have hBridge42 : (q11EdgeS003G029082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (213621852838982081514277351327399008200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213621852838982081514277351327399008199999999 rfl
  have hInt45 : (2 : Int) * 213621852838982081514277351327399008200000000 ≤ (217276149780307296925751593659939324467414041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224584743662957727748700078325019957002242123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G029082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G029082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G029082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 217276149780307296925751593659939324467414041 : Int) - (Nat.log2 26702731604872760189284668915924876025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G029082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G029082F00LogDown_exact : rdn (q11EdgeS003G029082F00LogArgument / pow2z q11EdgeS003G029082F00LogK) = q11EdgeS003G029082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G029082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G029082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F00LogArgument = N3.frac (217276149780307296925751593659939324467414041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213621852838982081514277351327399008200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (217276149780307296925751593659939324467414041 : Int) * 1 * (213621852838982081514277351327399008200000000 : Int) = (217276149780307296925751593659939324467414041 : Int) * 26702731604872760189284668915924876025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F00LogArgument / pow2z q11EdgeS003G029082F00LogK) = N3.frac (217276149780307296925751593659939324467414041) (213621852838982081514277351327399008200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (213621852838982081514277351327399008200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1118320293298 : Int) * 213621852838982081514277351327399008200000000 ≤ (217276149780307296925751593659939324467414041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95025465510503846290559572861929445668002816 rfl
  have hInt18 : (217276149780307296925751593659939324467414041 : Int) * 1099511627776 < ((1118320293298 : Int)+1) * 213621852838982081514277351327399008200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118596387328478235223717778465469562531997183 rfl
  have hBridge19 : (rdn (q11EdgeS003G029082F00LogArgument / pow2z q11EdgeS003G029082F00LogK)) = N3.frac (1118320293298) 1099511627776 := root129_rdn_cert (1118320293298 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082F00LogDown = N3.frac (559160146649) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1118320293298 : Int) * 549755813888 = (559160146649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G029082F00LogArgument / pow2z q11EdgeS003G029082F00LogK)) = q11EdgeS003G029082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082F00LogUp_exact : rup (q11EdgeS003G029082F00LogArgument / pow2z q11EdgeS003G029082F00LogK) = q11EdgeS003G029082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G029082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G029082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G029082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F00LogArgument = N3.frac (217276149780307296925751593659939324467414041) (26702731604872760189284668915924876025000000) := rfl
  have hInt10 : (26702731604872760189284668915924876025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213621852838982081514277351327399008200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (217276149780307296925751593659939324467414041 : Int) * 1 * (213621852838982081514277351327399008200000000 : Int) = (217276149780307296925751593659939324467414041 : Int) * 26702731604872760189284668915924876025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F00LogArgument / pow2z q11EdgeS003G029082F00LogK) = N3.frac (217276149780307296925751593659939324467414041) (213621852838982081514277351327399008200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (213621852838982081514277351327399008200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1118320293299 : Int)-1) * 213621852838982081514277351327399008200000000 < (217276149780307296925751593659939324467414041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95025465510503846290559572861929445668002815 rfl
  have hInt18 : (217276149780307296925751593659939324467414041 : Int) * 1099511627776 ≤ (1118320293299 : Int) * 213621852838982081514277351327399008200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118596387328478235223717778465469562531997184 rfl
  have hBridge19 : (rup (q11EdgeS003G029082F00LogArgument / pow2z q11EdgeS003G029082F00LogK)) = N3.frac (1118320293299) 1099511627776 := root129_rup_cert (1118320293299 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G029082F00LogUp = N3.frac (1118320293299) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1118320293299 : Int) * 1099511627776 = (1118320293299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G029082F00LogArgument / pow2z q11EdgeS003G029082F00LogK)) = q11EdgeS003G029082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G029082F00LogY_exact : logCoordinate q11EdgeS003G029082F00LogDown = q11EdgeS003G029082F00LogY := by
  have hBridge1 : q11EdgeS003G029082F00LogDown = N3.frac (559160146649) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((559160146649 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (9404332761 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G029082F00LogDown - (1 : Rat)) = N3.frac (9404332761) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((559160146649 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1108915960537 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G029082F00LogDown + (1 : Rat)) = N3.frac (1108915960537) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9404332761 : Int) * 549755813888 * (1108915960537 : Int) = (9404332761 : Int) * 549755813888 * (1108915960537 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G029082F00LogDown - (1 : Rat)) / (q11EdgeS003G029082F00LogDown + (1 : Rat))) = N3.frac (9404332761) (1108915960537) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G029082F00LogDown = ((q11EdgeS003G029082F00LogDown - (1 : Rat)) / (q11EdgeS003G029082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G029082F00LogDown = N3.frac (9404332761) (1108915960537) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G029082F00LogY = N3.frac (9404332761) (1108915960537) := rfl
  have hInt23 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9404332761 : Int) * 1108915960537 = (9404332761 : Int) * 1108915960537 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G029082F00LogDown = q11EdgeS003G029082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G029082F00LogH0 : Rat := ((154653390068929551145740470179690691294144895246016334610448083718443878643849647899378632159991664270444890988016078234964 : Rat) / 154649682363473008661333995740720446638797254062255172318717960835986038980669657669561041953729474562152946173479653906695)
def q11EdgeS003G029082F00LogH1 : Rat := ((125768101560057697286116771804611249770208880601823959489436002997982973692614974270951176386311767 : Rat) / 377288022772520308625921102287324386652915224656801597355927993452782079678279868027296655550276965)
def q11EdgeS003G029082F00LogH2 : Rat := ((20455344699562899465730771527397828776544912815875242625618308696245297824 : Rat) / 102271469263201183009219475378148536077422331169842839574830870847301707495)
def q11EdgeS003G029082F00LogH3 : Rat := ((2376366804080531272772133413491899470297836540465 : Rat) / 16633637105771993274971300032482291659856326201771)
def q11EdgeS003G029082F00LogH4 : Rat := ((13527436656142787315560148 : Rat) / 121739766145836036791508531)
def q11EdgeS003G029082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082F00LogP1 : Rat := ((88441474679617883121 : Rat) / 1229694607533697341328369)
def q11EdgeS003G029082F00LogP2 : Rat := ((7821894443505491141842387765869216700641 : Rat) / 1512148827797453934088300002952935605441484200161)
def q11EdgeS003G029082F00LogP3 : Rat := ((691779879371934707369598066051381137498172413462056383780561 : Rat) / 1859481259330930600167626825057246110498587839451687992269652197223667409)
def q11EdgeS003G029082F00LogP4 : Rat := ((61182032685342076955980916589888343338590224437578679296024829787403225809810881 : Rat) / 2286594077409213991672249104771662949411607422162433923369260566380497452595635563801797912425921)
def q11EdgeS003G029082F00LogP5 : Rat := ((5411029194588235018860398805654004613176186544776609468645223113044393253343842773389015898572039601 : Rat) / 2811812406608600157478799922558553575250859164768275860340326560654291617830357412173837126431444992039144475881448252849)
def q11EdgeS003G029082F00LogP6 : Rat := ((478559401503848534858417343369425448108513060882178705897822922092905922617357108238169221869242373519755074351001474721 : Rat) / 3457670553802943579192163741526547180858212198720129853302643837149354410328258899702782685081279599149347629293483223161657081518322255848773281)
theorem q11EdgeS003G029082F00LogH6_exact : hsum (q11EdgeS003G029082F00LogY ^ 2) 6 0 = q11EdgeS003G029082F00LogH6 := by
  have hBridge1 : q11EdgeS003G029082F00LogY = N3.frac (9404332761) (1108915960537) := rfl
  have hInt2 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9404332761 : Int) * (9404332761 : Int) * (1229694607533697341328369 : Int) = (88441474679617883121 : Int) * 1108915960537 * 1108915960537 := rfl
  have hBridge6 : (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) = N3.frac (88441474679617883121) (1229694607533697341328369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F00LogY ^ 2) = (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) := pow_two q11EdgeS003G029082F00LogY
  have hBridge8 : (q11EdgeS003G029082F00LogY ^ 2) = N3.frac (88441474679617883121) (1229694607533697341328369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G029082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G029082F00LogH5_exact : hsum (q11EdgeS003G029082F00LogY ^ 2) 5 1 = q11EdgeS003G029082F00LogH5 := by
  have hBridge1 : q11EdgeS003G029082F00LogY = N3.frac (9404332761) (1108915960537) := rfl
  have hInt2 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9404332761 : Int) * (9404332761 : Int) * (1229694607533697341328369 : Int) = (88441474679617883121 : Int) * 1108915960537 * 1108915960537 := rfl
  have hBridge6 : (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) = N3.frac (88441474679617883121) (1229694607533697341328369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F00LogY ^ 2) = (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) := pow_two q11EdgeS003G029082F00LogY
  have hBridge8 : (q11EdgeS003G029082F00LogY ^ 2) = N3.frac (88441474679617883121) (1229694607533697341328369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88441474679617883121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1229694607533697341328369 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G029082F00LogY ^ 2) * q11EdgeS003G029082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082F00LogY ^ 2) * q11EdgeS003G029082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G029082F00LogY ^ 2) * q11EdgeS003G029082F00LogH6)) = q11EdgeS003G029082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F00LogY ^ 2) 5 0 q11EdgeS003G029082F00LogH6 q11EdgeS003G029082F00LogH5 q11EdgeS003G029082F00LogH6_exact hBridge32
theorem q11EdgeS003G029082F00LogH4_exact : hsum (q11EdgeS003G029082F00LogY ^ 2) 4 2 = q11EdgeS003G029082F00LogH4 := by
  have hBridge1 : q11EdgeS003G029082F00LogY = N3.frac (9404332761) (1108915960537) := rfl
  have hInt2 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9404332761 : Int) * (9404332761 : Int) * (1229694607533697341328369 : Int) = (88441474679617883121 : Int) * 1108915960537 * 1108915960537 := rfl
  have hBridge6 : (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) = N3.frac (88441474679617883121) (1229694607533697341328369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F00LogY ^ 2) = (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) := pow_two q11EdgeS003G029082F00LogY
  have hBridge8 : (q11EdgeS003G029082F00LogY ^ 2) = N3.frac (88441474679617883121) (1229694607533697341328369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F00LogH4 = N3.frac (13527436656142787315560148) (121739766145836036791508531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13526640682870670754612059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88441474679617883121 : Int) * (1 : Int) * (13526640682870670754612059 : Int) = (88441474679617883121 : Int) * 1229694607533697341328369 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G029082F00LogY ^ 2) * q11EdgeS003G029082F00LogH5) = N3.frac (88441474679617883121) (13526640682870670754612059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13526640682870670754612059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (121739766145836036791508531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13526640682870670754612059 + (88441474679617883121 : Int) * 9) * (121739766145836036791508531 : Int) = (13527436656142787315560148 : Int) * 9 * 13526640682870670754612059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082F00LogY ^ 2) * q11EdgeS003G029082F00LogH5)) = N3.frac (13527436656142787315560148) (121739766145836036791508531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121739766145836036791508531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121739766145836036791508531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13527436656142787315560148 : Int) * 121739766145836036791508531 = (13527436656142787315560148 : Int) * 121739766145836036791508531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G029082F00LogY ^ 2) * q11EdgeS003G029082F00LogH5)) = q11EdgeS003G029082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F00LogY ^ 2) 4 1 q11EdgeS003G029082F00LogH5 q11EdgeS003G029082F00LogH4 q11EdgeS003G029082F00LogH5_exact hBridge32
theorem q11EdgeS003G029082F00LogH3_exact : hsum (q11EdgeS003G029082F00LogY ^ 2) 3 3 = q11EdgeS003G029082F00LogH3 := by
  have hBridge1 : q11EdgeS003G029082F00LogY = N3.frac (9404332761) (1108915960537) := rfl
  have hInt2 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9404332761 : Int) * (9404332761 : Int) * (1229694607533697341328369 : Int) = (88441474679617883121 : Int) * 1108915960537 * 1108915960537 := rfl
  have hBridge6 : (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) = N3.frac (88441474679617883121) (1229694607533697341328369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F00LogY ^ 2) = (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) := pow_two q11EdgeS003G029082F00LogY
  have hBridge8 : (q11EdgeS003G029082F00LogY ^ 2) = N3.frac (88441474679617883121) (1229694607533697341328369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F00LogH3 = N3.frac (2376366804080531272772133413491899470297836540465) (16633637105771993274971300032482291659856326201771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F00LogH4 = N3.frac (13527436656142787315560148) (121739766145836036791508531) := rfl
  have hInt19 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (121739766145836036791508531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16633637105771993274971300032482291659856326201771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88441474679617883121 : Int) * (13527436656142787315560148 : Int) * (16633637105771993274971300032482291659856326201771 : Int) = (132931827389376347661980280143518889789940212 : Int) * 1229694607533697341328369 * 121739766145836036791508531 := rfl
  have hBridge23 : ((q11EdgeS003G029082F00LogY ^ 2) * q11EdgeS003G029082F00LogH4) = N3.frac (132931827389376347661980280143518889789940212) (16633637105771993274971300032482291659856326201771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16633637105771993274971300032482291659856326201771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16633637105771993274971300032482291659856326201771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16633637105771993274971300032482291659856326201771 + (132931827389376347661980280143518889789940212 : Int) * 7) * (16633637105771993274971300032482291659856326201771 : Int) = (2376366804080531272772133413491899470297836540465 : Int) * 7 * 16633637105771993274971300032482291659856326201771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082F00LogY ^ 2) * q11EdgeS003G029082F00LogH4)) = N3.frac (2376366804080531272772133413491899470297836540465) (16633637105771993274971300032482291659856326201771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16633637105771993274971300032482291659856326201771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16633637105771993274971300032482291659856326201771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2376366804080531272772133413491899470297836540465 : Int) * 16633637105771993274971300032482291659856326201771 = (2376366804080531272772133413491899470297836540465 : Int) * 16633637105771993274971300032482291659856326201771 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G029082F00LogY ^ 2) * q11EdgeS003G029082F00LogH4)) = q11EdgeS003G029082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F00LogY ^ 2) 3 2 q11EdgeS003G029082F00LogH4 q11EdgeS003G029082F00LogH3 q11EdgeS003G029082F00LogH4_exact hBridge32
theorem q11EdgeS003G029082F00LogH2_exact : hsum (q11EdgeS003G029082F00LogY ^ 2) 2 4 = q11EdgeS003G029082F00LogH2 := by
  have hBridge1 : q11EdgeS003G029082F00LogY = N3.frac (9404332761) (1108915960537) := rfl
  have hInt2 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9404332761 : Int) * (9404332761 : Int) * (1229694607533697341328369 : Int) = (88441474679617883121 : Int) * 1108915960537 * 1108915960537 := rfl
  have hBridge6 : (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) = N3.frac (88441474679617883121) (1229694607533697341328369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F00LogY ^ 2) = (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) := pow_two q11EdgeS003G029082F00LogY
  have hBridge8 : (q11EdgeS003G029082F00LogY ^ 2) = N3.frac (88441474679617883121) (1229694607533697341328369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F00LogH2 = N3.frac (20455344699562899465730771527397828776544912815875242625618308696245297824) (102271469263201183009219475378148536077422331169842839574830870847301707495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F00LogH3 = N3.frac (2376366804080531272772133413491899470297836540465) (16633637105771993274971300032482291659856326201771) := rfl
  have hInt19 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16633637105771993274971300032482291659856326201771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20454293852640236601843895075629707215484466233968567914966174169460341499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88441474679617883121 : Int) * (2376366804080531272772133413491899470297836540465 : Int) * (20454293852640236601843895075629707215484466233968567914966174169460341499 : Int) = (210169384532572777375290353624312212089316381334942130426905356991265 : Int) * 1229694607533697341328369 * 16633637105771993274971300032482291659856326201771 := rfl
  have hBridge23 : ((q11EdgeS003G029082F00LogY ^ 2) * q11EdgeS003G029082F00LogH3) = N3.frac (210169384532572777375290353624312212089316381334942130426905356991265) (20454293852640236601843895075629707215484466233968567914966174169460341499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20454293852640236601843895075629707215484466233968567914966174169460341499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102271469263201183009219475378148536077422331169842839574830870847301707495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20454293852640236601843895075629707215484466233968567914966174169460341499 + (210169384532572777375290353624312212089316381334942130426905356991265 : Int) * 5) * (102271469263201183009219475378148536077422331169842839574830870847301707495 : Int) = (20455344699562899465730771527397828776544912815875242625618308696245297824 : Int) * 5 * 20454293852640236601843895075629707215484466233968567914966174169460341499 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082F00LogY ^ 2) * q11EdgeS003G029082F00LogH3)) = N3.frac (20455344699562899465730771527397828776544912815875242625618308696245297824) (102271469263201183009219475378148536077422331169842839574830870847301707495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102271469263201183009219475378148536077422331169842839574830870847301707495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102271469263201183009219475378148536077422331169842839574830870847301707495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20455344699562899465730771527397828776544912815875242625618308696245297824 : Int) * 102271469263201183009219475378148536077422331169842839574830870847301707495 = (20455344699562899465730771527397828776544912815875242625618308696245297824 : Int) * 102271469263201183009219475378148536077422331169842839574830870847301707495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G029082F00LogY ^ 2) * q11EdgeS003G029082F00LogH3)) = q11EdgeS003G029082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F00LogY ^ 2) 2 3 q11EdgeS003G029082F00LogH3 q11EdgeS003G029082F00LogH2 q11EdgeS003G029082F00LogH3_exact hBridge32
theorem q11EdgeS003G029082F00LogH1_exact : hsum (q11EdgeS003G029082F00LogY ^ 2) 1 5 = q11EdgeS003G029082F00LogH1 := by
  have hBridge1 : q11EdgeS003G029082F00LogY = N3.frac (9404332761) (1108915960537) := rfl
  have hInt2 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9404332761 : Int) * (9404332761 : Int) * (1229694607533697341328369 : Int) = (88441474679617883121 : Int) * 1108915960537 * 1108915960537 := rfl
  have hBridge6 : (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) = N3.frac (88441474679617883121) (1229694607533697341328369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F00LogY ^ 2) = (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) := pow_two q11EdgeS003G029082F00LogY
  have hBridge8 : (q11EdgeS003G029082F00LogY ^ 2) = N3.frac (88441474679617883121) (1229694607533697341328369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F00LogH1 = N3.frac (125768101560057697286116771804611249770208880601823959489436002997982973692614974270951176386311767) (377288022772520308625921102287324386652915224656801597355927993452782079678279868027296655550276965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F00LogH2 = N3.frac (20455344699562899465730771527397828776544912815875242625618308696245297824) (102271469263201183009219475378148536077422331169842839574830870847301707495) := rfl
  have hInt19 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102271469263201183009219475378148536077422331169842839574830870847301707495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125762674257506769541973700762441462217638408218933865785309331150927359892759956009098885183425655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88441474679617883121 : Int) * (20455344699562899465730771527397828776544912815875242625618308696245297824 : Int) * (125762674257506769541973700762441462217638408218933865785309331150927359892759956009098885183425655 : Int) = (1809100850309248047690347389929184190157460963364568042223949018537933285006087284097067628704 : Int) * 1229694607533697341328369 * 102271469263201183009219475378148536077422331169842839574830870847301707495 := rfl
  have hBridge23 : ((q11EdgeS003G029082F00LogY ^ 2) * q11EdgeS003G029082F00LogH2) = N3.frac (1809100850309248047690347389929184190157460963364568042223949018537933285006087284097067628704) (125762674257506769541973700762441462217638408218933865785309331150927359892759956009098885183425655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125762674257506769541973700762441462217638408218933865785309331150927359892759956009098885183425655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (377288022772520308625921102287324386652915224656801597355927993452782079678279868027296655550276965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125762674257506769541973700762441462217638408218933865785309331150927359892759956009098885183425655 + (1809100850309248047690347389929184190157460963364568042223949018537933285006087284097067628704 : Int) * 3) * (377288022772520308625921102287324386652915224656801597355927993452782079678279868027296655550276965 : Int) = (125768101560057697286116771804611249770208880601823959489436002997982973692614974270951176386311767 : Int) * 3 * 125762674257506769541973700762441462217638408218933865785309331150927359892759956009098885183425655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082F00LogY ^ 2) * q11EdgeS003G029082F00LogH2)) = N3.frac (125768101560057697286116771804611249770208880601823959489436002997982973692614974270951176386311767) (377288022772520308625921102287324386652915224656801597355927993452782079678279868027296655550276965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (377288022772520308625921102287324386652915224656801597355927993452782079678279868027296655550276965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (377288022772520308625921102287324386652915224656801597355927993452782079678279868027296655550276965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125768101560057697286116771804611249770208880601823959489436002997982973692614974270951176386311767 : Int) * 377288022772520308625921102287324386652915224656801597355927993452782079678279868027296655550276965 = (125768101560057697286116771804611249770208880601823959489436002997982973692614974270951176386311767 : Int) * 377288022772520308625921102287324386652915224656801597355927993452782079678279868027296655550276965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G029082F00LogY ^ 2) * q11EdgeS003G029082F00LogH2)) = q11EdgeS003G029082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F00LogY ^ 2) 1 4 q11EdgeS003G029082F00LogH2 q11EdgeS003G029082F00LogH1 q11EdgeS003G029082F00LogH2_exact hBridge32
theorem q11EdgeS003G029082F00LogH0_exact : hsum (q11EdgeS003G029082F00LogY ^ 2) 0 6 = q11EdgeS003G029082F00LogH0 := by
  have hBridge1 : q11EdgeS003G029082F00LogY = N3.frac (9404332761) (1108915960537) := rfl
  have hInt2 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9404332761 : Int) * (9404332761 : Int) * (1229694607533697341328369 : Int) = (88441474679617883121 : Int) * 1108915960537 * 1108915960537 := rfl
  have hBridge6 : (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) = N3.frac (88441474679617883121) (1229694607533697341328369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F00LogY ^ 2) = (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) := pow_two q11EdgeS003G029082F00LogY
  have hBridge8 : (q11EdgeS003G029082F00LogY ^ 2) = N3.frac (88441474679617883121) (1229694607533697341328369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G029082F00LogH0 = N3.frac (154653390068929551145740470179690691294144895246016334610448083718443878643849647899378632159991664270444890988016078234964) (154649682363473008661333995740720446638797254062255172318717960835986038980669657669561041953729474562152946173479653906695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G029082F00LogH1 = N3.frac (125768101560057697286116771804611249770208880601823959489436002997982973692614974270951176386311767) (377288022772520308625921102287324386652915224656801597355927993452782079678279868027296655550276965) := rfl
  have hInt19 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (377288022772520308625921102287324386652915224656801597355927993452782079678279868027296655550276965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (154649682363473008661333995740720446638797254062255172318717960835986038980669657669561041953729474562152946173479653906695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (88441474679617883121 : Int) * (125768101560057697286116771804611249770208880601823959489436002997982973692614974270951176386311767 : Int) * (154649682363473008661333995740720446638797254062255172318717960835986038980669657669561041953729474562152946173479653906695 : Int) = (3707705456542484406474438970244655347641183761162291730122882457839663179990229817590206262189708291944814536424328269 : Int) * 1229694607533697341328369 * 377288022772520308625921102287324386652915224656801597355927993452782079678279868027296655550276965 := rfl
  have hBridge23 : ((q11EdgeS003G029082F00LogY ^ 2) * q11EdgeS003G029082F00LogH1) = N3.frac (3707705456542484406474438970244655347641183761162291730122882457839663179990229817590206262189708291944814536424328269) (154649682363473008661333995740720446638797254062255172318717960835986038980669657669561041953729474562152946173479653906695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (154649682363473008661333995740720446638797254062255172318717960835986038980669657669561041953729474562152946173479653906695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (154649682363473008661333995740720446638797254062255172318717960835986038980669657669561041953729474562152946173479653906695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 154649682363473008661333995740720446638797254062255172318717960835986038980669657669561041953729474562152946173479653906695 + (3707705456542484406474438970244655347641183761162291730122882457839663179990229817590206262189708291944814536424328269 : Int) * 1) * (154649682363473008661333995740720446638797254062255172318717960835986038980669657669561041953729474562152946173479653906695 : Int) = (154653390068929551145740470179690691294144895246016334610448083718443878643849647899378632159991664270444890988016078234964 : Int) * 1 * 154649682363473008661333995740720446638797254062255172318717960835986038980669657669561041953729474562152946173479653906695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082F00LogY ^ 2) * q11EdgeS003G029082F00LogH1)) = N3.frac (154653390068929551145740470179690691294144895246016334610448083718443878643849647899378632159991664270444890988016078234964) (154649682363473008661333995740720446638797254062255172318717960835986038980669657669561041953729474562152946173479653906695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (154649682363473008661333995740720446638797254062255172318717960835986038980669657669561041953729474562152946173479653906695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154649682363473008661333995740720446638797254062255172318717960835986038980669657669561041953729474562152946173479653906695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154653390068929551145740470179690691294144895246016334610448083718443878643849647899378632159991664270444890988016078234964 : Int) * 154649682363473008661333995740720446638797254062255172318717960835986038980669657669561041953729474562152946173479653906695 = (154653390068929551145740470179690691294144895246016334610448083718443878643849647899378632159991664270444890988016078234964 : Int) * 154649682363473008661333995740720446638797254062255172318717960835986038980669657669561041953729474562152946173479653906695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G029082F00LogY ^ 2) * q11EdgeS003G029082F00LogH1)) = q11EdgeS003G029082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G029082F00LogY ^ 2) 0 5 q11EdgeS003G029082F00LogH1 q11EdgeS003G029082F00LogH0 q11EdgeS003G029082F00LogH1_exact hBridge32
theorem q11EdgeS003G029082F00LogP0_exact : (q11EdgeS003G029082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G029082F00LogP0 := by
  have hBridge1 : q11EdgeS003G029082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G029082F00LogP1_exact : (q11EdgeS003G029082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G029082F00LogP1 := by
  have hBridge1 : q11EdgeS003G029082F00LogP1 = N3.frac (88441474679617883121) (1229694607533697341328369) := rfl
  have hBridge2 : q11EdgeS003G029082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082F00LogY = N3.frac (9404332761) (1108915960537) := rfl
  have hInt4 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9404332761 : Int) * (9404332761 : Int) * (1229694607533697341328369 : Int) = (88441474679617883121 : Int) * 1108915960537 * 1108915960537 := rfl
  have hBridge8 : (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) = N3.frac (88441474679617883121) (1229694607533697341328369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F00LogY ^ 2) = (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) := pow_two q11EdgeS003G029082F00LogY
  have hBridge10 : (q11EdgeS003G029082F00LogY ^ 2) = N3.frac (88441474679617883121) (1229694607533697341328369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (88441474679617883121 : Int) * (1229694607533697341328369 : Int) = (88441474679617883121 : Int) * 1 * 1229694607533697341328369 := rfl
  have hBridge15 : (q11EdgeS003G029082F00LogP0 * (q11EdgeS003G029082F00LogY ^ 2)) = N3.frac (88441474679617883121) (1229694607533697341328369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88441474679617883121 : Int) * 1229694607533697341328369 = (88441474679617883121 : Int) * 1229694607533697341328369 := rfl
  have hBridge19 : (q11EdgeS003G029082F00LogP0 * (q11EdgeS003G029082F00LogY ^ 2)) = q11EdgeS003G029082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F00LogY ^ 2) 0 q11EdgeS003G029082F00LogP0 q11EdgeS003G029082F00LogP1 q11EdgeS003G029082F00LogP0_exact hBridge19
theorem q11EdgeS003G029082F00LogP2_exact : (q11EdgeS003G029082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G029082F00LogP2 := by
  have hBridge1 : q11EdgeS003G029082F00LogP2 = N3.frac (7821894443505491141842387765869216700641) (1512148827797453934088300002952935605441484200161) := rfl
  have hBridge2 : q11EdgeS003G029082F00LogP1 = N3.frac (88441474679617883121) (1229694607533697341328369) := rfl
  have hBridge3 : q11EdgeS003G029082F00LogY = N3.frac (9404332761) (1108915960537) := rfl
  have hInt4 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9404332761 : Int) * (9404332761 : Int) * (1229694607533697341328369 : Int) = (88441474679617883121 : Int) * 1108915960537 * 1108915960537 := rfl
  have hBridge8 : (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) = N3.frac (88441474679617883121) (1229694607533697341328369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F00LogY ^ 2) = (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) := pow_two q11EdgeS003G029082F00LogY
  have hBridge10 : (q11EdgeS003G029082F00LogY ^ 2) = N3.frac (88441474679617883121) (1229694607533697341328369) := hBridge9.trans hBridge8
  have hInt11 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1512148827797453934088300002952935605441484200161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88441474679617883121 : Int) * (88441474679617883121 : Int) * (1512148827797453934088300002952935605441484200161 : Int) = (7821894443505491141842387765869216700641 : Int) * 1229694607533697341328369 * 1229694607533697341328369 := rfl
  have hBridge15 : (q11EdgeS003G029082F00LogP1 * (q11EdgeS003G029082F00LogY ^ 2)) = N3.frac (7821894443505491141842387765869216700641) (1512148827797453934088300002952935605441484200161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1512148827797453934088300002952935605441484200161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1512148827797453934088300002952935605441484200161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7821894443505491141842387765869216700641 : Int) * 1512148827797453934088300002952935605441484200161 = (7821894443505491141842387765869216700641 : Int) * 1512148827797453934088300002952935605441484200161 := rfl
  have hBridge19 : (q11EdgeS003G029082F00LogP1 * (q11EdgeS003G029082F00LogY ^ 2)) = q11EdgeS003G029082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F00LogY ^ 2) 1 q11EdgeS003G029082F00LogP1 q11EdgeS003G029082F00LogP2 q11EdgeS003G029082F00LogP1_exact hBridge19
theorem q11EdgeS003G029082F00LogP3_exact : (q11EdgeS003G029082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G029082F00LogP3 := by
  have hBridge1 : q11EdgeS003G029082F00LogP3 = N3.frac (691779879371934707369598066051381137498172413462056383780561) (1859481259330930600167626825057246110498587839451687992269652197223667409) := rfl
  have hBridge2 : q11EdgeS003G029082F00LogP2 = N3.frac (7821894443505491141842387765869216700641) (1512148827797453934088300002952935605441484200161) := rfl
  have hBridge3 : q11EdgeS003G029082F00LogY = N3.frac (9404332761) (1108915960537) := rfl
  have hInt4 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9404332761 : Int) * (9404332761 : Int) * (1229694607533697341328369 : Int) = (88441474679617883121 : Int) * 1108915960537 * 1108915960537 := rfl
  have hBridge8 : (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) = N3.frac (88441474679617883121) (1229694607533697341328369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F00LogY ^ 2) = (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) := pow_two q11EdgeS003G029082F00LogY
  have hBridge10 : (q11EdgeS003G029082F00LogY ^ 2) = N3.frac (88441474679617883121) (1229694607533697341328369) := hBridge9.trans hBridge8
  have hInt11 : (1512148827797453934088300002952935605441484200161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1859481259330930600167626825057246110498587839451687992269652197223667409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7821894443505491141842387765869216700641 : Int) * (88441474679617883121 : Int) * (1859481259330930600167626825057246110498587839451687992269652197223667409 : Int) = (691779879371934707369598066051381137498172413462056383780561 : Int) * 1512148827797453934088300002952935605441484200161 * 1229694607533697341328369 := rfl
  have hBridge15 : (q11EdgeS003G029082F00LogP2 * (q11EdgeS003G029082F00LogY ^ 2)) = N3.frac (691779879371934707369598066051381137498172413462056383780561) (1859481259330930600167626825057246110498587839451687992269652197223667409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1859481259330930600167626825057246110498587839451687992269652197223667409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1859481259330930600167626825057246110498587839451687992269652197223667409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (691779879371934707369598066051381137498172413462056383780561 : Int) * 1859481259330930600167626825057246110498587839451687992269652197223667409 = (691779879371934707369598066051381137498172413462056383780561 : Int) * 1859481259330930600167626825057246110498587839451687992269652197223667409 := rfl
  have hBridge19 : (q11EdgeS003G029082F00LogP2 * (q11EdgeS003G029082F00LogY ^ 2)) = q11EdgeS003G029082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F00LogY ^ 2) 2 q11EdgeS003G029082F00LogP2 q11EdgeS003G029082F00LogP3 q11EdgeS003G029082F00LogP2_exact hBridge19
theorem q11EdgeS003G029082F00LogP4_exact : (q11EdgeS003G029082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G029082F00LogP4 := by
  have hBridge1 : q11EdgeS003G029082F00LogP4 = N3.frac (61182032685342076955980916589888343338590224437578679296024829787403225809810881) (2286594077409213991672249104771662949411607422162433923369260566380497452595635563801797912425921) := rfl
  have hBridge2 : q11EdgeS003G029082F00LogP3 = N3.frac (691779879371934707369598066051381137498172413462056383780561) (1859481259330930600167626825057246110498587839451687992269652197223667409) := rfl
  have hBridge3 : q11EdgeS003G029082F00LogY = N3.frac (9404332761) (1108915960537) := rfl
  have hInt4 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9404332761 : Int) * (9404332761 : Int) * (1229694607533697341328369 : Int) = (88441474679617883121 : Int) * 1108915960537 * 1108915960537 := rfl
  have hBridge8 : (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) = N3.frac (88441474679617883121) (1229694607533697341328369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F00LogY ^ 2) = (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) := pow_two q11EdgeS003G029082F00LogY
  have hBridge10 : (q11EdgeS003G029082F00LogY ^ 2) = N3.frac (88441474679617883121) (1229694607533697341328369) := hBridge9.trans hBridge8
  have hInt11 : (1859481259330930600167626825057246110498587839451687992269652197223667409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2286594077409213991672249104771662949411607422162433923369260566380497452595635563801797912425921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (691779879371934707369598066051381137498172413462056383780561 : Int) * (88441474679617883121 : Int) * (2286594077409213991672249104771662949411607422162433923369260566380497452595635563801797912425921 : Int) = (61182032685342076955980916589888343338590224437578679296024829787403225809810881 : Int) * 1859481259330930600167626825057246110498587839451687992269652197223667409 * 1229694607533697341328369 := rfl
  have hBridge15 : (q11EdgeS003G029082F00LogP3 * (q11EdgeS003G029082F00LogY ^ 2)) = N3.frac (61182032685342076955980916589888343338590224437578679296024829787403225809810881) (2286594077409213991672249104771662949411607422162433923369260566380497452595635563801797912425921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2286594077409213991672249104771662949411607422162433923369260566380497452595635563801797912425921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2286594077409213991672249104771662949411607422162433923369260566380497452595635563801797912425921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61182032685342076955980916589888343338590224437578679296024829787403225809810881 : Int) * 2286594077409213991672249104771662949411607422162433923369260566380497452595635563801797912425921 = (61182032685342076955980916589888343338590224437578679296024829787403225809810881 : Int) * 2286594077409213991672249104771662949411607422162433923369260566380497452595635563801797912425921 := rfl
  have hBridge19 : (q11EdgeS003G029082F00LogP3 * (q11EdgeS003G029082F00LogY ^ 2)) = q11EdgeS003G029082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F00LogY ^ 2) 3 q11EdgeS003G029082F00LogP3 q11EdgeS003G029082F00LogP4 q11EdgeS003G029082F00LogP3_exact hBridge19
theorem q11EdgeS003G029082F00LogP5_exact : (q11EdgeS003G029082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G029082F00LogP5 := by
  have hBridge1 : q11EdgeS003G029082F00LogP5 = N3.frac (5411029194588235018860398805654004613176186544776609468645223113044393253343842773389015898572039601) (2811812406608600157478799922558553575250859164768275860340326560654291617830357412173837126431444992039144475881448252849) := rfl
  have hBridge2 : q11EdgeS003G029082F00LogP4 = N3.frac (61182032685342076955980916589888343338590224437578679296024829787403225809810881) (2286594077409213991672249104771662949411607422162433923369260566380497452595635563801797912425921) := rfl
  have hBridge3 : q11EdgeS003G029082F00LogY = N3.frac (9404332761) (1108915960537) := rfl
  have hInt4 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9404332761 : Int) * (9404332761 : Int) * (1229694607533697341328369 : Int) = (88441474679617883121 : Int) * 1108915960537 * 1108915960537 := rfl
  have hBridge8 : (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) = N3.frac (88441474679617883121) (1229694607533697341328369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F00LogY ^ 2) = (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) := pow_two q11EdgeS003G029082F00LogY
  have hBridge10 : (q11EdgeS003G029082F00LogY ^ 2) = N3.frac (88441474679617883121) (1229694607533697341328369) := hBridge9.trans hBridge8
  have hInt11 : (2286594077409213991672249104771662949411607422162433923369260566380497452595635563801797912425921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2811812406608600157478799922558553575250859164768275860340326560654291617830357412173837126431444992039144475881448252849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61182032685342076955980916589888343338590224437578679296024829787403225809810881 : Int) * (88441474679617883121 : Int) * (2811812406608600157478799922558553575250859164768275860340326560654291617830357412173837126431444992039144475881448252849 : Int) = (5411029194588235018860398805654004613176186544776609468645223113044393253343842773389015898572039601 : Int) * 2286594077409213991672249104771662949411607422162433923369260566380497452595635563801797912425921 * 1229694607533697341328369 := rfl
  have hBridge15 : (q11EdgeS003G029082F00LogP4 * (q11EdgeS003G029082F00LogY ^ 2)) = N3.frac (5411029194588235018860398805654004613176186544776609468645223113044393253343842773389015898572039601) (2811812406608600157478799922558553575250859164768275860340326560654291617830357412173837126431444992039144475881448252849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2811812406608600157478799922558553575250859164768275860340326560654291617830357412173837126431444992039144475881448252849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2811812406608600157478799922558553575250859164768275860340326560654291617830357412173837126431444992039144475881448252849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5411029194588235018860398805654004613176186544776609468645223113044393253343842773389015898572039601 : Int) * 2811812406608600157478799922558553575250859164768275860340326560654291617830357412173837126431444992039144475881448252849 = (5411029194588235018860398805654004613176186544776609468645223113044393253343842773389015898572039601 : Int) * 2811812406608600157478799922558553575250859164768275860340326560654291617830357412173837126431444992039144475881448252849 := rfl
  have hBridge19 : (q11EdgeS003G029082F00LogP4 * (q11EdgeS003G029082F00LogY ^ 2)) = q11EdgeS003G029082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F00LogY ^ 2) 4 q11EdgeS003G029082F00LogP4 q11EdgeS003G029082F00LogP5 q11EdgeS003G029082F00LogP4_exact hBridge19
theorem q11EdgeS003G029082F00LogP6_exact : (q11EdgeS003G029082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G029082F00LogP6 := by
  have hBridge1 : q11EdgeS003G029082F00LogP6 = N3.frac (478559401503848534858417343369425448108513060882178705897822922092905922617357108238169221869242373519755074351001474721) (3457670553802943579192163741526547180858212198720129853302643837149354410328258899702782685081279599149347629293483223161657081518322255848773281) := rfl
  have hBridge2 : q11EdgeS003G029082F00LogP5 = N3.frac (5411029194588235018860398805654004613176186544776609468645223113044393253343842773389015898572039601) (2811812406608600157478799922558553575250859164768275860340326560654291617830357412173837126431444992039144475881448252849) := rfl
  have hBridge3 : q11EdgeS003G029082F00LogY = N3.frac (9404332761) (1108915960537) := rfl
  have hInt4 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9404332761 : Int) * (9404332761 : Int) * (1229694607533697341328369 : Int) = (88441474679617883121 : Int) * 1108915960537 * 1108915960537 := rfl
  have hBridge8 : (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) = N3.frac (88441474679617883121) (1229694607533697341328369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F00LogY ^ 2) = (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) := pow_two q11EdgeS003G029082F00LogY
  have hBridge10 : (q11EdgeS003G029082F00LogY ^ 2) = N3.frac (88441474679617883121) (1229694607533697341328369) := hBridge9.trans hBridge8
  have hInt11 : (2811812406608600157478799922558553575250859164768275860340326560654291617830357412173837126431444992039144475881448252849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3457670553802943579192163741526547180858212198720129853302643837149354410328258899702782685081279599149347629293483223161657081518322255848773281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5411029194588235018860398805654004613176186544776609468645223113044393253343842773389015898572039601 : Int) * (88441474679617883121 : Int) * (3457670553802943579192163741526547180858212198720129853302643837149354410328258899702782685081279599149347629293483223161657081518322255848773281 : Int) = (478559401503848534858417343369425448108513060882178705897822922092905922617357108238169221869242373519755074351001474721 : Int) * 2811812406608600157478799922558553575250859164768275860340326560654291617830357412173837126431444992039144475881448252849 * 1229694607533697341328369 := rfl
  have hBridge15 : (q11EdgeS003G029082F00LogP5 * (q11EdgeS003G029082F00LogY ^ 2)) = N3.frac (478559401503848534858417343369425448108513060882178705897822922092905922617357108238169221869242373519755074351001474721) (3457670553802943579192163741526547180858212198720129853302643837149354410328258899702782685081279599149347629293483223161657081518322255848773281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3457670553802943579192163741526547180858212198720129853302643837149354410328258899702782685081279599149347629293483223161657081518322255848773281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3457670553802943579192163741526547180858212198720129853302643837149354410328258899702782685081279599149347629293483223161657081518322255848773281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (478559401503848534858417343369425448108513060882178705897822922092905922617357108238169221869242373519755074351001474721 : Int) * 3457670553802943579192163741526547180858212198720129853302643837149354410328258899702782685081279599149347629293483223161657081518322255848773281 = (478559401503848534858417343369425448108513060882178705897822922092905922617357108238169221869242373519755074351001474721 : Int) * 3457670553802943579192163741526547180858212198720129853302643837149354410328258899702782685081279599149347629293483223161657081518322255848773281 := rfl
  have hBridge19 : (q11EdgeS003G029082F00LogP5 * (q11EdgeS003G029082F00LogY ^ 2)) = q11EdgeS003G029082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F00LogY ^ 2) 5 q11EdgeS003G029082F00LogP5 q11EdgeS003G029082F00LogP6 q11EdgeS003G029082F00LogP5_exact hBridge19
def q11EdgeS003G029082F00LogPositive : QI := ⟨((1152509878601 : Rat) / 549755813888), ((576254939301 : Rat) / 274877906944)⟩
theorem q11EdgeS003G029082F00LogPositive_exact : logPos q11EdgeS003G029082F00LogArgument q11EdgeS003G029082F00LogK = q11EdgeS003G029082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G029082F00LogArgument q11EdgeS003G029082F00LogK q11EdgeS003G029082F00LogDown q11EdgeS003G029082F00LogUp q11EdgeS003G029082F00LogY q11EdgeS003G029082F00LogH0 q11EdgeS003G029082F00LogP6 q11EdgeS003G029082F00LogPositive
    q11EdgeS003G029082F00LogDown_exact q11EdgeS003G029082F00LogUp_exact q11EdgeS003G029082F00LogY_exact q11EdgeS003G029082F00LogH0_exact q11EdgeS003G029082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F00LogDown = N3.frac (559160146649) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G029082F00LogUp = N3.frac (1118320293299) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G029082F00LogY = N3.frac (9404332761) (1108915960537) := rfl
  have hBridge7 : q11EdgeS003G029082F00LogH0 = N3.frac (154653390068929551145740470179690691294144895246016334610448083718443878643849647899378632159991664270444890988016078234964) (154649682363473008661333995740720446638797254062255172318717960835986038980669657669561041953729474562152946173479653906695) := rfl
  have hBridge8 : q11EdgeS003G029082F00LogP6 = N3.frac (478559401503848534858417343369425448108513060882178705897822922092905922617357108238169221869242373519755074351001474721) (3457670553802943579192163741526547180858212198720129853302643837149354410328258899702782685081279599149347629293483223161657081518322255848773281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (559160146649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 559160146648 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G029082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1108915960537 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1108915960536 rfl
  have hInt15 : (0 : Int) * 1108915960537 ≤ (9404332761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9404332761 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G029082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (154649682363473008661333995740720446638797254062255172318717960835986038980669657669561041953729474562152946173479653906695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (171493501064832619762956508418593280888857510078843719608207581044831405931771217810132251785274475393538141812668649047569010500095215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9404332761 : Int) * (154653390068929551145740470179690691294144895246016334610448083718443878643849647899378632159991664270444890988016078234964 : Int) * (171493501064832619762956508418593280888857510078843719608207581044831405931771217810132251785274475393538141812668649047569010500095215 : Int) = (1454411942824946226040912189314408724984264325843024570318175086603032467870263494898441301965577801785458052363673262939811000855604 : Int) * 1108915960537 * 154649682363473008661333995740720446638797254062255172318717960835986038980669657669561041953729474562152946173479653906695 := rfl
  have hBridge21 : (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogH0) = N3.frac (1454411942824946226040912189314408724984264325843024570318175086603032467870263494898441301965577801785458052363673262939811000855604) (171493501064832619762956508418593280888857510078843719608207581044831405931771217810132251785274475393538141812668649047569010500095215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (171493501064832619762956508418593280888857510078843719608207581044831405931771217810132251785274475393538141812668649047569010500095215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (171493501064832619762956508418593280888857510078843719608207581044831405931771217810132251785274475393538141812668649047569010500095215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1454411942824946226040912189314408724984264325843024570318175086603032467870263494898441301965577801785458052363673262939811000855604 : Int) * (171493501064832619762956508418593280888857510078843719608207581044831405931771217810132251785274475393538141812668649047569010500095215 : Int) = (2908823885649892452081824378628817449968528651686049140636350173206064935740526989796882603931155603570916104727346525879622001711208 : Int) * 1 * 171493501064832619762956508418593280888857510078843719608207581044831405931771217810132251785274475393538141812668649047569010500095215 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogH0)) = N3.frac (2908823885649892452081824378628817449968528651686049140636350173206064935740526989796882603931155603570916104727346525879622001711208) (171493501064832619762956508418593280888857510078843719608207581044831405931771217810132251785274475393538141812668649047569010500095215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3457670553802943579192163741526547180858212198720129853302643837149354410328258899702782685081279599149347629293483223161657081518322255848773281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3834266063390891917337894981938294861746433840348303518312470192434079749858598451238730005038679146607761154454906747086803688580498434709247089113256011897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9404332761 : Int) * (478559401503848534858417343369425448108513060882178705897822922092905922617357108238169221869242373519755074351001474721 : Int) * (3834266063390891917337894981938294861746433840348303518312470192434079749858598451238730005038679146607761154454906747086803688580498434709247089113256011897 : Int) = (4500531857647195443950864718859673867393994861450660764931480024815065853761342320240437803886793711541231526415113981878013634681 : Int) * 1108915960537 * 3457670553802943579192163741526547180858212198720129853302643837149354410328258899702782685081279599149347629293483223161657081518322255848773281 := rfl
  have hBridge31 : (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogP6) = N3.frac (4500531857647195443950864718859673867393994861450660764931480024815065853761342320240437803886793711541231526415113981878013634681) (3834266063390891917337894981938294861746433840348303518312470192434079749858598451238730005038679146607761154454906747086803688580498434709247089113256011897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1108915960537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (9404332761 : Int) * (9404332761 : Int) * (1229694607533697341328369 : Int) = (88441474679617883121 : Int) * 1108915960537 * 1108915960537 := rfl
  have hBridge36 : (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) = N3.frac (88441474679617883121) (1229694607533697341328369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G029082F00LogY ^ 2) = (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogY) := pow_two q11EdgeS003G029082F00LogY
  have hBridge38 : (q11EdgeS003G029082F00LogY ^ 2) = N3.frac (88441474679617883121) (1229694607533697341328369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1229694607533697341328369 - (88441474679617883121 : Int) * 1) * (1229694607533697341328369 : Int) = (1229606166059017723445248 : Int) * 1 * 1229694607533697341328369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G029082F00LogY ^ 2)) = N3.frac (1229606166059017723445248) (1229694607533697341328369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3834266063390891917337894981938294861746433840348303518312470192434079749858598451238730005038679146607761154454906747086803688580498434709247089113256011897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1229694607533697341328369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3833990297243034746126662110872405352476758560906818022293310569316023475943163350230882882382515017510275000721378680858868171045755496132843775629851623424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1229606166059017723445248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4500531857647195443950864718859673867393994861450660764931480024815065853761342320240437803886793711541231526415113981878013634681 : Int) * 1229694607533697341328369 * (3833990297243034746126662110872405352476758560906818022293310569316023475943163350230882882382515017510275000721378680858868171045755496132843775629851623424 : Int) = (4500531857647195443950864718859673867393994861450660764931480024815065853761342320240437803886793711541231526415113981878013634681 : Int) * 3834266063390891917337894981938294861746433840348303518312470192434079749858598451238730005038679146607761154454906747086803688580498434709247089113256011897 * (1229606166059017723445248 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogP6) / ((1 : Rat) - (q11EdgeS003G029082F00LogY ^ 2))) = N3.frac (4500531857647195443950864718859673867393994861450660764931480024815065853761342320240437803886793711541231526415113981878013634681) (3833990297243034746126662110872405352476758560906818022293310569316023475943163350230882882382515017510275000721378680858868171045755496132843775629851623424) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3833990297243034746126662110872405352476758560906818022293310569316023475943163350230882882382515017510275000721378680858868171045755496132843775629851623424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1916995148621517373063331055436202676238379280453409011146655284658011737971581675115441441191257508755137500360689340429434085522877748066421887814925811712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (4500531857647195443950864718859673867393994861450660764931480024815065853761342320240437803886793711541231526415113981878013634681 : Int) * (1916995148621517373063331055436202676238379280453409011146655284658011737971581675115441441191257508755137500360689340429434085522877748066421887814925811712 : Int) = (4500531857647195443950864718859673867393994861450660764931480024815065853761342320240437803886793711541231526415113981878013634681 : Int) * 1 * 3833990297243034746126662110872405352476758560906818022293310569316023475943163350230882882382515017510275000721378680858868171045755496132843775629851623424 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogP6) / ((1 : Rat) - (q11EdgeS003G029082F00LogY ^ 2)))) = N3.frac (4500531857647195443950864718859673867393994861450660764931480024815065853761342320240437803886793711541231526415113981878013634681) (1916995148621517373063331055436202676238379280453409011146655284658011737971581675115441441191257508755137500360689340429434085522877748066421887814925811712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G029082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G029082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G029082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G029082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1118320293299 : Int) * 549755813888 - (559160146649 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G029082F00LogUp - q11EdgeS003G029082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1118320293298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (559160146649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1118320293298 : Int) = (1 : Int) * 1099511627776 * (559160146649 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G029082F00LogUp - q11EdgeS003G029082F00LogDown) / q11EdgeS003G029082F00LogDown) = N3.frac (1) (1118320293298) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (171493501064832619762956508418593280888857510078843719608207581044831405931771217810132251785274475393538141812668649047569010500095215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1916995148621517373063331055436202676238379280453409011146655284658011737971581675115441441191257508755137500360689340429434085522877748066421887814925811712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (105434733174183455518483208048991147193110860424937495613066040656190645588436992131349279265519162981532562519837913723618874703758276143653203829820919644160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2908823885649892452081824378628817449968528651686049140636350173206064935740526989796882603931155603570916104727346525879622001711208 : Int) * 1916995148621517373063331055436202676238379280453409011146655284658011737971581675115441441191257508755137500360689340429434085522877748066421887814925811712 - (4500531857647195443950864718859673867393994861450660764931480024815065853761342320240437803886793711541231526415113981878013634681 : Int) * 171493501064832619762956508418593280888857510078843719608207581044831405931771217810132251785274475393538141812668649047569010500095215) * (105434733174183455518483208048991147193110860424937495613066040656190645588436992131349279265519162981532562519837913723618874703758276143653203829820919644160 : Int) = (1788353892887429419975443671293603709797645655240622969793845049811142420016796412249032214990547630422002436154936958598367149552456725521268765087898062337 : Int) * 171493501064832619762956508418593280888857510078843719608207581044831405931771217810132251785274475393538141812668649047569010500095215 * 1916995148621517373063331055436202676238379280453409011146655284658011737971581675115441441191257508755137500360689340429434085522877748066421887814925811712 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogP6) / ((1 : Rat) - (q11EdgeS003G029082F00LogY ^ 2))))) = N3.frac (1788353892887429419975443671293603709797645655240622969793845049811142420016796412249032214990547630422002436154936958598367149552456725521268765087898062337) (105434733174183455518483208048991147193110860424937495613066040656190645588436992131349279265519162981532562519837913723618874703758276143653203829820919644160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G029082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (105434733174183455518483208048991147193110860424937495613066040656190645588436992131349279265519162981532562519837913723618874703758276143653203829820919644160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (10055039708536477615211792759799113005934797327512502251917461457842888411372851575026443411399761484292274715408126232492339582801654447903938658697216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1788353892887429419975443671293603709797645655240622969793845049811142420016796412249032214990547630422002436154936958598367149552456725521268765087898062337 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 105434733174183455518483208048991147193110860424937495613066040656190645588436992131349279265519162981532562519837913723618874703758276143653203829820919644160) * (10055039708536477615211792759799113005934797327512502251917461457842888411372851575026443411399761484292274715408126232492339582801654447903938658697216000000000000000000000 : Int) = (21079417990800248649349463744228950362772004039499135839981585979981695341671728115511405235096290993914058346468379760124411367281072092853221378994167080793633956141089841 : Int) * 105434733174183455518483208048991147193110860424937495613066040656190645588436992131349279265519162981532562519837913723618874703758276143653203829820919644160 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogP6) / ((1 : Rat) - (q11EdgeS003G029082F00LogY ^ 2))))) + ((q11EdgeS003G029082F00LogK : Rat) * L2.lo)) = N3.frac (21079417990800248649349463744228950362772004039499135839981585979981695341671728115511405235096290993914058346468379760124411367281072092853221378994167080793633956141089841) (10055039708536477615211792759799113005934797327512502251917461457842888411372851575026443411399761484292274715408126232492339582801654447903938658697216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (171493501064832619762956508418593280888857510078843719608207581044831405931771217810132251785274475393538141812668649047569010500095215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1916995148621517373063331055436202676238379280453409011146655284658011737971581675115441441191257508755137500360689340429434085522877748066421887814925811712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (105434733174183455518483208048991147193110860424937495613066040656190645588436992131349279265519162981532562519837913723618874703758276143653203829820919644160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2908823885649892452081824378628817449968528651686049140636350173206064935740526989796882603931155603570916104727346525879622001711208 : Int) * 1916995148621517373063331055436202676238379280453409011146655284658011737971581675115441441191257508755137500360689340429434085522877748066421887814925811712 + (4500531857647195443950864718859673867393994861450660764931480024815065853761342320240437803886793711541231526415113981878013634681 : Int) * 171493501064832619762956508418593280888857510078843719608207581044831405931771217810132251785274475393538141812668649047569010500095215) * (105434733174183455518483208048991147193110860424937495613066040656190645588436992131349279265519162981532562519837913723618874703758276143653203829820919644160 : Int) = (1788353892887429419975444166352108050989144489835742044357970463150577179589480554711834944647791544169657662603095386145675419087924631183806771669397877247 : Int) * 171493501064832619762956508418593280888857510078843719608207581044831405931771217810132251785274475393538141812668649047569010500095215 * 1916995148621517373063331055436202676238379280453409011146655284658011737971581675115441441191257508755137500360689340429434085522877748066421887814925811712 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogP6) / ((1 : Rat) - (q11EdgeS003G029082F00LogY ^ 2))))) = N3.frac (1788353892887429419975444166352108050989144489835742044357970463150577179589480554711834944647791544169657662603095386145675419087924631183806771669397877247) (105434733174183455518483208048991147193110860424937495613066040656190645588436992131349279265519162981532562519837913723618874703758276143653203829820919644160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (105434733174183455518483208048991147193110860424937495613066040656190645588436992131349279265519162981532562519837913723618874703758276143653203829820919644160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1118320293298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (105434733174183455518483208048991147193110860424937495613066040656190645588436992131349279265519162981532562519837913723618874703758276143653203829820919644160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1788353892887429419975444166352108050989144489835742044357970463150577179589480554711834944647791544169657662603095386145675419087924631183806771669397877247 : Int) * 1118320293298 + (1 : Int) * 105434733174183455518483208048991147193110860424937495613066040656190645588436992131349279265519162981532562519837913723618874703758276143653203829820919644160) * (105434733174183455518483208048991147193110860424937495613066040656190645588436992131349279265519162981532562519837913723618874703758276143653203829820919644160 : Int) = (1788353892981708969229843817884383439907954962762844100881826355273744602791633565695599141492413721302789372836542176393870235874332368579133434493217223167 : Int) * 105434733174183455518483208048991147193110860424937495613066040656190645588436992131349279265519162981532562519837913723618874703758276143653203829820919644160 * 1118320293298 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogP6) / ((1 : Rat) - (q11EdgeS003G029082F00LogY ^ 2))))) + ((q11EdgeS003G029082F00LogUp - q11EdgeS003G029082F00LogDown) / q11EdgeS003G029082F00LogDown)) = N3.frac (1788353892981708969229843817884383439907954962762844100881826355273744602791633565695599141492413721302789372836542176393870235874332368579133434493217223167) (105434733174183455518483208048991147193110860424937495613066040656190645588436992131349279265519162981532562519837913723618874703758276143653203829820919644160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G029082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (105434733174183455518483208048991147193110860424937495613066040656190645588436992131349279265519162981532562519837913723618874703758276143653203829820919644160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10055039708536477615211792759799113005934797327512502251917461457842888411372851575026443411399761484292274715408126232492339582801654447903938658697216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1788353892981708969229843817884383439907954962762844100881826355273744602791633565695599141492413721302789372836542176393870235874332368579133434493217223167 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 105434733174183455518483208048991147193110860424937495613066040656190645588436992131349279265519162981532562519837913723618874703758276143653203829820919644160) * (10055039708536477615211792759799113005934797327512502251917461457842888411372851575026443411399761484292274715408126232492339582801654447903938658697216000000000000000000000 : Int) = (21079417990809239847848256807022045960674851227654233283816588296145465508985688693992615835307165271722708818582767530466294146772629155405551519443366184078561287253900239 : Int) * 105434733174183455518483208048991147193110860424937495613066040656190645588436992131349279265519162981532562519837913723618874703758276143653203829820919644160 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogP6) / ((1 : Rat) - (q11EdgeS003G029082F00LogY ^ 2))))) + ((q11EdgeS003G029082F00LogUp - q11EdgeS003G029082F00LogDown) / q11EdgeS003G029082F00LogDown)) + ((q11EdgeS003G029082F00LogK : Rat) * L2.hi)) = N3.frac (21079417990809239847848256807022045960674851227654233283816588296145465508985688693992615835307165271722708818582767530466294146772629155405551519443366184078561287253900239) (10055039708536477615211792759799113005934797327512502251917461457842888411372851575026443411399761484292274715408126232492339582801654447903938658697216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (10055039708536477615211792759799113005934797327512502251917461457842888411372851575026443411399761484292274715408126232492339582801654447903938658697216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2305019757202 : Int) * 10055039708536477615211792759799113005934797327512502251917461457842888411372851575026443411399761484292274715408126232492339582801654447903938658697216000000000000000000000 ≤ (21079417990800248649349463744228950362772004039499135839981585979981695341671728115511405235096290993914058346468379760124411367281072092853221378994167080793633956141089841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8260305935979795890575972160564952125395831829229414214566391160568432363014245859620059334525000661364434210464370238645853696012409773401690659372945054996282596567023616 rfl
  have hInt114 : (21079417990800248649349463744228950362772004039499135839981585979981695341671728115511405235096290993914058346468379760124411367281072092853221378994167080793633956141089841 : Int) * 1099511627776 < ((2305019757202 : Int)+1) * 10055039708536477615211792759799113005934797327512502251917461457842888411372851575026443411399761484292274715408126232492339582801654447903938658697216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1794733772556681724635820599234160880538965498283088037351070297274456048358605715406384076874760822927840504943755993846485886789244674502247999324270945003717403432976383 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogP6) / ((1 : Rat) - (q11EdgeS003G029082F00LogY ^ 2))))) + ((q11EdgeS003G029082F00LogK : Rat) * L2.lo))) = N3.frac (2305019757202) 1099511627776 := root129_rdn_cert (2305019757202 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10055039708536477615211792759799113005934797327512502251917461457842888411372851575026443411399761484292274715408126232492339582801654447903938658697216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2305019757204 : Int)-1) * 10055039708536477615211792759799113005934797327512502251917461457842888411372851575026443411399761484292274715408126232492339582801654447903938658697216000000000000000000000 < (21079417990809239847848256807022045960674851227654233283816588296145465508985688693992615835307165271722708818582767530466294146772629155405551519443366184078561287253900239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8091193524508406318377301344905322872856771324637044572606062163246209247011859153517961972602954025393553333327034913498689608912321232543357889005727612713772787605438463 rfl
  have hInt118 : (21079417990809239847848256807022045960674851227654233283816588296145465508985688693992615835307165271722708818582767530466294146772629155405551519443366184078561287253900239 : Int) * 1099511627776 ≤ (2305019757204 : Int) * 10055039708536477615211792759799113005934797327512502251917461457842888411372851575026443411399761484292274715408126232492339582801654447903938658697216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1963846184028071296834491414893790133078026002875457679311399294596679164360992421508481438796807458898721382081091318993649973889333215360580769691488387286227212394561536 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogP6) / ((1 : Rat) - (q11EdgeS003G029082F00LogY ^ 2))))) + ((q11EdgeS003G029082F00LogUp - q11EdgeS003G029082F00LogDown) / q11EdgeS003G029082F00LogDown)) + ((q11EdgeS003G029082F00LogK : Rat) * L2.hi))) = N3.frac (2305019757204) 1099511627776 := root129_rup_cert (2305019757204 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G029082F00LogPositive.lo = N3.frac (1152509878601) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G029082F00LogPositive.hi = N3.frac (576254939301) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2305019757202 : Int) * 549755813888 = (1152509878601 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogP6) / ((1 : Rat) - (q11EdgeS003G029082F00LogY ^ 2))))) + ((q11EdgeS003G029082F00LogK : Rat) * L2.lo))) = q11EdgeS003G029082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2305019757204 : Int) * 274877906944 = (576254939301 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G029082F00LogY * q11EdgeS003G029082F00LogP6) / ((1 : Rat) - (q11EdgeS003G029082F00LogY ^ 2))))) + ((q11EdgeS003G029082F00LogUp - q11EdgeS003G029082F00LogDown) / q11EdgeS003G029082F00LogDown)) + ((q11EdgeS003G029082F00LogK : Rat) * L2.hi))) = q11EdgeS003G029082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G029082F00LogValue : QI := ⟨((1152509878601 : Rat) / 549755813888), ((576254939301 : Rat) / 274877906944)⟩
theorem q11EdgeS003G029082F00LogValue_exact : logI q11EdgeS003G029082F00LogArgument = q11EdgeS003G029082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G029082F00LogArgument q11EdgeS003G029082F00LogK q11EdgeS003G029082F00LogPositive q11EdgeS003G029082F00LogValue q11EdgeS003G029082F00LogK_exact q11EdgeS003G029082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F00LogArgument = N3.frac (217276149780307296925751593659939324467414041) (26702731604872760189284668915924876025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26702731604872760189284668915924876025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26702731604872760189284668915924876024999999 rfl
  have hInt7 : (0 : Int) * 26702731604872760189284668915924876025000000 < (217276149780307296925751593659939324467414041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217276149780307296925751593659939324467414040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G029082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082F00LogPositive.lo = N3.frac (1152509878601) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G029082F00LogPositive.hi = N3.frac (576254939301) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G029082F00LogValue.lo = N3.frac (1152509878601) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G029082F00LogValue.hi = N3.frac (576254939301) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1152509878601 : Int) * 549755813888 = (1152509878601 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G029082F00LogPositive.lo = q11EdgeS003G029082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (576254939301 : Int) * 274877906944 = (576254939301 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G029082F00LogPositive.hi = q11EdgeS003G029082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G029082F00AtanMagnitude : Rat := ((14590580511977680935429 : Rat) / 2095497579050000000000)
def q11EdgeS003G029082F00AtanReduced : Rat := ((2095497579050000000000 : Rat) / 14590580511977680935429)
def q11EdgeS003G029082F00AtanRatio : Rat := ((-6208590195777680935429 : Rat) / 60457819626960723741716)
def q11EdgeS003G029082F00AtanDown : Rat := ((-112912062567 : Rat) / 1099511627776)
def q11EdgeS003G029082F00AtanUp : Rat := ((-56456031283 : Rat) / 549755813888)
def q11EdgeS003G029082F00AtanIndex : Nat := 1
theorem q11EdgeS003G029082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G029082F00AtanArgument = q11EdgeS003G029082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G029082F00AtanArgument = N3.frac (14590580511977680935429) (2095497579050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (0 : Int) * 2095497579050000000000 ≤ (14590580511977680935429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14590580511977680935429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G029082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G029082F00AtanMagnitude = N3.frac (14590580511977680935429) (2095497579050000000000) := rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14590580511977680935429 : Int) * 2095497579050000000000 = (14590580511977680935429 : Int) * 2095497579050000000000 := rfl
  have hBridge11 : q11EdgeS003G029082F00AtanArgument = q11EdgeS003G029082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G029082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G029082F00AtanMagnitude = q11EdgeS003G029082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G029082F00AtanMagnitude = N3.frac (14590580511977680935429) (2095497579050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt5 : (1 : Int) * 2095497579050000000000 < (14590580511977680935429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12495082932927680935428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G029082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2095497579050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14590580511977680935429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14590580511977680935429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2095497579050000000000 * (14590580511977680935429 : Int) = (2095497579050000000000 : Int) * 1 * (14590580511977680935429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G029082F00AtanMagnitude) = N3.frac (2095497579050000000000) (14590580511977680935429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G029082F00AtanReduced = N3.frac (2095497579050000000000) (14590580511977680935429) := rfl
  have hInt14 : (14590580511977680935429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14590580511977680935429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2095497579050000000000 : Int) * 14590580511977680935429 = (2095497579050000000000 : Int) * 14590580511977680935429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G029082F00AtanMagnitude) = q11EdgeS003G029082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G029082F00AtanIndex_exact : atIdx q11EdgeS003G029082F00AtanReduced = q11EdgeS003G029082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G029082F00AtanReduced = N3.frac (2095497579050000000000) (14590580511977680935429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (14590580511977680935429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14590580511977680935428 rfl
  have hInt12 : (1 : Int) * 14590580511977680935429 ≤ (2095497579050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2173400120422319064571 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G029082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (14590580511977680935429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14590580511977680935428 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2095497579050000000000 : Int) * 8 < (3 : Int) * 14590580511977680935429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27007760903533042806286 rfl
  have hBridge25 : q11EdgeS003G029082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G029082F00AtanIndex]
theorem q11EdgeS003G029082F00AtanRatio_exact : (q11EdgeS003G029082F00AtanReduced - (q11EdgeS003G029082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G029082F00AtanReduced * ((q11EdgeS003G029082F00AtanIndex : Rat) / 4)) = q11EdgeS003G029082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G029082F00AtanReduced = N3.frac (2095497579050000000000) (14590580511977680935429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G029082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G029082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G029082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G029082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14590580511977680935429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58362322047910723741716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2095497579050000000000 : Int) * 4 - (1 : Int) * 14590580511977680935429) * (58362322047910723741716 : Int) = (-6208590195777680935429 : Int) * 14590580511977680935429 * 4 := rfl
  have hBridge16 : (q11EdgeS003G029082F00AtanReduced - ((q11EdgeS003G029082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6208590195777680935429) (58362322047910723741716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14590580511977680935429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14590580511977680935429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2095497579050000000000 : Int) * (1 : Int) * (14590580511977680935429 : Int) = (523874394762500000000 : Int) * 14590580511977680935429 * 4 := rfl
  have hBridge22 : (q11EdgeS003G029082F00AtanReduced * ((q11EdgeS003G029082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (523874394762500000000) (14590580511977680935429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14590580511977680935429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14590580511977680935429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 14590580511977680935429 + (523874394762500000000 : Int) * 1) * (14590580511977680935429 : Int) = (15114454906740180935429 : Int) * 1 * 14590580511977680935429 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G029082F00AtanReduced * ((q11EdgeS003G029082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (15114454906740180935429) (14590580511977680935429) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (58362322047910723741716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14590580511977680935429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60457819626960723741716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15114454906740180935429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-6208590195777680935429 : Int) * 14590580511977680935429 * (60457819626960723741716 : Int) = (-6208590195777680935429 : Int) * 58362322047910723741716 * (15114454906740180935429 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G029082F00AtanReduced - ((q11EdgeS003G029082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082F00AtanReduced * ((q11EdgeS003G029082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6208590195777680935429) (60457819626960723741716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G029082F00AtanRatio = N3.frac (-6208590195777680935429) (60457819626960723741716) := rfl
  have hInt35 : (60457819626960723741716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (60457819626960723741716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-6208590195777680935429 : Int) * 60457819626960723741716 = (-6208590195777680935429 : Int) * 60457819626960723741716 := rfl
  have hBridge38 : ((q11EdgeS003G029082F00AtanReduced - ((q11EdgeS003G029082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G029082F00AtanReduced * ((q11EdgeS003G029082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G029082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G029082F00AtanDown_exact : rdn q11EdgeS003G029082F00AtanRatio = q11EdgeS003G029082F00AtanDown := by
  have hBridge1 : q11EdgeS003G029082F00AtanRatio = N3.frac (-6208590195777680935429) (60457819626960723741716) := rfl
  have hInt2 : 0 < (60457819626960723741716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-112912062567 : Int) * 60457819626960723741716 ≤ (-6208590195777680935429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30157351652337201069068 rfl
  have hInt4 : (-6208590195777680935429 : Int) * 1099511627776 < ((-112912062567 : Int)+1) * 60457819626960723741716 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30300467974623522672647 rfl
  have hBridge5 : (rdn q11EdgeS003G029082F00AtanRatio) = N3.frac (-112912062567) 1099511627776 := root129_rdn_cert (-112912062567 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082F00AtanDown = N3.frac (-112912062567) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-112912062567 : Int) * 1099511627776 = (-112912062567 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G029082F00AtanRatio) = q11EdgeS003G029082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G029082F00AtanUp_exact : rup q11EdgeS003G029082F00AtanRatio = q11EdgeS003G029082F00AtanUp := by
  have hBridge1 : q11EdgeS003G029082F00AtanRatio = N3.frac (-6208590195777680935429) (60457819626960723741716) := rfl
  have hInt2 : 0 < (60457819626960723741716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-112912062566 : Int)-1) * 60457819626960723741716 < (-6208590195777680935429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30157351652337201069067 rfl
  have hInt4 : (-6208590195777680935429 : Int) * 1099511627776 ≤ (-112912062566 : Int) * 60457819626960723741716 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30300467974623522672648 rfl
  have hBridge5 : (rup q11EdgeS003G029082F00AtanRatio) = N3.frac (-112912062566) 1099511627776 := root129_rup_cert (-112912062566 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G029082F00AtanUp = N3.frac (-56456031283) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-112912062566 : Int) * 549755813888 = (-56456031283 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G029082F00AtanRatio) = q11EdgeS003G029082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G029082F00AtanH0 : Rat := ((990693379651081863356320923440228627666447026495236854832198272848588474179317111062888991328291400280834192195136554278477 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G029082F00AtanH1 : Rat := ((817190433546891288015209656153447930820091345846624322078809824237464015778944829849471578024563241 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G029082F00AtanH2 : Rat := ((135030748861098512930495937335107573580794627818112806221008756493289547757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G029082F00AtanH3 : Rat := ((15945791093763142418985896737868888088115289463591 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G029082F00AtanH4 : Rat := ((13183441810902713818102535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G029082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G029082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G029082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G029082F00AtanP1 : Rat := ((12749133873134122629489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G029082F00AtanP2 : Rat := ((162540414515095874846526066041535043572401121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G029082F00AtanP3 : Rat := ((2072249504447670035641410826566922379219899609218142259497971257169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G029082F00AtanP4 : Rat := ((26419386350739189759816826756272938775031041991673613474841282112801231675609449322056641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G029082F00AtanP5 : Rat := ((336824293431626300322302376423200014125542681156412119481931063766167124775529940970639824607390118096314886449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G029082F00AtanP6 : Rat := ((4294218008683614034827560275238251886058467735396752290990607661270028480550475558164395520951287446970283325001806582508474333894561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G029082F00AtanH6_exact : hsum (-q11EdgeS003G029082F00AtanDown ^ 2) 6 0 = q11EdgeS003G029082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G029082F00AtanDown = N3.frac (-112912062567) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112912062567 : Int) * (-112912062567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12749133873134122629489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F00AtanDown ^ 2) = (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) := pow_two q11EdgeS003G029082F00AtanDown
  have hBridge8 : (q11EdgeS003G029082F00AtanDown ^ 2) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F00AtanDown ^ 2)) = N3.frac (-12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G029082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G029082F00AtanH5_exact : hsum (-q11EdgeS003G029082F00AtanDown ^ 2) 5 1 = q11EdgeS003G029082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G029082F00AtanDown = N3.frac (-112912062567) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112912062567 : Int) * (-112912062567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12749133873134122629489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F00AtanDown ^ 2) = (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) := pow_two q11EdgeS003G029082F00AtanDown
  have hBridge8 : (q11EdgeS003G029082F00AtanDown ^ 2) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F00AtanDown ^ 2)) = N3.frac (-12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12749133873134122629489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F00AtanDown ^ 2)) * q11EdgeS003G029082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082F00AtanDown ^ 2)) * q11EdgeS003G029082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G029082F00AtanDown ^ 2)) * q11EdgeS003G029082F00AtanH6)) = q11EdgeS003G029082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F00AtanDown ^ 2) 5 0 q11EdgeS003G029082F00AtanH6 q11EdgeS003G029082F00AtanH5 q11EdgeS003G029082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d8a27afa89d48a11 : q11EdgeS003G029082F00AtanH4 = N3.frac (13183441810902713818102535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G029082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F00AtanH4_exact : hsum (-q11EdgeS003G029082F00AtanDown ^ 2) 4 2 = q11EdgeS003G029082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G029082F00AtanDown = N3.frac (-112912062567) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112912062567 : Int) * (-112912062567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12749133873134122629489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F00AtanDown ^ 2) = (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) := pow_two q11EdgeS003G029082F00AtanDown
  have hBridge8 : (q11EdgeS003G029082F00AtanDown ^ 2) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F00AtanDown ^ 2)) = N3.frac (-12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F00AtanH4 = N3.frac (13183441810902713818102535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d8a27afa89d48a11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12749133873134122629489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12749133873134122629489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F00AtanDown ^ 2)) * q11EdgeS003G029082F00AtanH5) = N3.frac (-12749133873134122629489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12749133873134122629489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13183441810902713818102535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082F00AtanDown ^ 2)) * q11EdgeS003G029082F00AtanH5)) = N3.frac (13183441810902713818102535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13183441810902713818102535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13183441810902713818102535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G029082F00AtanDown ^ 2)) * q11EdgeS003G029082F00AtanH5)) = q11EdgeS003G029082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F00AtanDown ^ 2) 4 1 q11EdgeS003G029082F00AtanH5 q11EdgeS003G029082F00AtanH4 q11EdgeS003G029082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6951f7b2bf9018bb : q11EdgeS003G029082F00AtanH3 = N3.frac (15945791093763142418985896737868888088115289463591) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G029082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F00AtanH3_exact : hsum (-q11EdgeS003G029082F00AtanDown ^ 2) 3 3 = q11EdgeS003G029082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G029082F00AtanDown = N3.frac (-112912062567) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112912062567 : Int) * (-112912062567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12749133873134122629489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F00AtanDown ^ 2) = (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) := pow_two q11EdgeS003G029082F00AtanDown
  have hBridge8 : (q11EdgeS003G029082F00AtanDown ^ 2) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F00AtanDown ^ 2)) = N3.frac (-12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F00AtanH3 = N3.frac (15945791093763142418985896737868888088115289463591) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6951f7b2bf9018bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F00AtanH4 = N3.frac (13183441810902713818102535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d8a27afa89d48a11
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12749133873134122629489 : Int) * (13183441810902713818102535 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-18675273839541383036376631715746446871424072735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F00AtanDown ^ 2)) * q11EdgeS003G029082F00AtanH4) = N3.frac (-18675273839541383036376631715746446871424072735) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-18675273839541383036376631715746446871424072735 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15945791093763142418985896737868888088115289463591 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082F00AtanDown ^ 2)) * q11EdgeS003G029082F00AtanH4)) = N3.frac (15945791093763142418985896737868888088115289463591) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15945791093763142418985896737868888088115289463591 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15945791093763142418985896737868888088115289463591 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G029082F00AtanDown ^ 2)) * q11EdgeS003G029082F00AtanH4)) = q11EdgeS003G029082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F00AtanDown ^ 2) 3 2 q11EdgeS003G029082F00AtanH4 q11EdgeS003G029082F00AtanH3 q11EdgeS003G029082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b6a8f68c05a35d92 : q11EdgeS003G029082F00AtanH2 = N3.frac (135030748861098512930495937335107573580794627818112806221008756493289547757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G029082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F00AtanH2_exact : hsum (-q11EdgeS003G029082F00AtanDown ^ 2) 2 4 = q11EdgeS003G029082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G029082F00AtanDown = N3.frac (-112912062567) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112912062567 : Int) * (-112912062567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12749133873134122629489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F00AtanDown ^ 2) = (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) := pow_two q11EdgeS003G029082F00AtanDown
  have hBridge8 : (q11EdgeS003G029082F00AtanDown ^ 2) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F00AtanDown ^ 2)) = N3.frac (-12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F00AtanH2 = N3.frac (135030748861098512930495937335107573580794627818112806221008756493289547757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b6a8f68c05a35d92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F00AtanH3 = N3.frac (15945791093763142418985896737868888088115289463591) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6951f7b2bf9018bb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12749133873134122629489 : Int) * (15945791093763142418985896737868888088115289463591 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-203295025367416089483594044419430427584326448261970710870984201248434999 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F00AtanDown ^ 2)) * q11EdgeS003G029082F00AtanH3) = N3.frac (-203295025367416089483594044419430427584326448261970710870984201248434999) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-203295025367416089483594044419430427584326448261970710870984201248434999 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135030748861098512930495937335107573580794627818112806221008756493289547757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082F00AtanDown ^ 2)) * q11EdgeS003G029082F00AtanH3)) = N3.frac (135030748861098512930495937335107573580794627818112806221008756493289547757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135030748861098512930495937335107573580794627818112806221008756493289547757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135030748861098512930495937335107573580794627818112806221008756493289547757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G029082F00AtanDown ^ 2)) * q11EdgeS003G029082F00AtanH3)) = q11EdgeS003G029082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F00AtanDown ^ 2) 2 3 q11EdgeS003G029082F00AtanH3 q11EdgeS003G029082F00AtanH2 q11EdgeS003G029082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3ac50f24ced41b0f : q11EdgeS003G029082F00AtanH1 = N3.frac (817190433546891288015209656153447930820091345846624322078809824237464015778944829849471578024563241) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G029082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F00AtanH1_exact : hsum (-q11EdgeS003G029082F00AtanDown ^ 2) 1 5 = q11EdgeS003G029082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G029082F00AtanDown = N3.frac (-112912062567) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112912062567 : Int) * (-112912062567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12749133873134122629489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F00AtanDown ^ 2) = (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) := pow_two q11EdgeS003G029082F00AtanDown
  have hBridge8 : (q11EdgeS003G029082F00AtanDown ^ 2) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F00AtanDown ^ 2)) = N3.frac (-12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F00AtanH1 = N3.frac (817190433546891288015209656153447930820091345846624322078809824237464015778944829849471578024563241) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ac50f24ced41b0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F00AtanH2 = N3.frac (135030748861098512930495937335107573580794627818112806221008756493289547757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b6a8f68c05a35d92
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12749133873134122629489 : Int) * (135030748861098512930495937335107573580794627818112806221008756493289547757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1721525094219697902291233573943211100649965086895664783600398258030192882200593969789608482006173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F00AtanDown ^ 2)) * q11EdgeS003G029082F00AtanH2) = N3.frac (-1721525094219697902291233573943211100649965086895664783600398258030192882200593969789608482006173) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1721525094219697902291233573943211100649965086895664783600398258030192882200593969789608482006173 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817190433546891288015209656153447930820091345846624322078809824237464015778944829849471578024563241 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082F00AtanDown ^ 2)) * q11EdgeS003G029082F00AtanH2)) = N3.frac (817190433546891288015209656153447930820091345846624322078809824237464015778944829849471578024563241) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817190433546891288015209656153447930820091345846624322078809824237464015778944829849471578024563241 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817190433546891288015209656153447930820091345846624322078809824237464015778944829849471578024563241 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G029082F00AtanDown ^ 2)) * q11EdgeS003G029082F00AtanH2)) = q11EdgeS003G029082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F00AtanDown ^ 2) 1 4 q11EdgeS003G029082F00AtanH2 q11EdgeS003G029082F00AtanH1 q11EdgeS003G029082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3b7ce7e53ad0d5ac : q11EdgeS003G029082F00AtanH0 = N3.frac (990693379651081863356320923440228627666447026495236854832198272848588474179317111062888991328291400280834192195136554278477) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G029082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F00AtanH0_exact : hsum (-q11EdgeS003G029082F00AtanDown ^ 2) 0 6 = q11EdgeS003G029082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G029082F00AtanDown = N3.frac (-112912062567) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112912062567 : Int) * (-112912062567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12749133873134122629489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G029082F00AtanDown ^ 2) = (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) := pow_two q11EdgeS003G029082F00AtanDown
  have hBridge8 : (q11EdgeS003G029082F00AtanDown ^ 2) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G029082F00AtanDown ^ 2)) = N3.frac (-12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G029082F00AtanH0 = N3.frac (990693379651081863356320923440228627666447026495236854832198272848588474179317111062888991328291400280834192195136554278477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3b7ce7e53ad0d5ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G029082F00AtanH1 = N3.frac (817190433546891288015209656153447930820091345846624322078809824237464015778944829849471578024563241) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ac50f24ced41b0f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12749133873134122629489 : Int) * (817190433546891288015209656153447930820091345846624322078809824237464015778944829849471578024563241 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3472823412377943661207957780930943950489703744014197607605579419560860297166748869524469684561664821988529014371230671283 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G029082F00AtanDown ^ 2)) * q11EdgeS003G029082F00AtanH1) = N3.frac (-3472823412377943661207957780930943950489703744014197607605579419560860297166748869524469684561664821988529014371230671283) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3472823412377943661207957780930943950489703744014197607605579419560860297166748869524469684561664821988529014371230671283 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990693379651081863356320923440228627666447026495236854832198272848588474179317111062888991328291400280834192195136554278477 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082F00AtanDown ^ 2)) * q11EdgeS003G029082F00AtanH1)) = N3.frac (990693379651081863356320923440228627666447026495236854832198272848588474179317111062888991328291400280834192195136554278477) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990693379651081863356320923440228627666447026495236854832198272848588474179317111062888991328291400280834192195136554278477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990693379651081863356320923440228627666447026495236854832198272848588474179317111062888991328291400280834192195136554278477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G029082F00AtanDown ^ 2)) * q11EdgeS003G029082F00AtanH1)) = q11EdgeS003G029082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G029082F00AtanDown ^ 2) 0 5 q11EdgeS003G029082F00AtanH1 q11EdgeS003G029082F00AtanH0 q11EdgeS003G029082F00AtanH1_exact hBridge33
theorem q11EdgeS003G029082F00AtanP0_exact : (q11EdgeS003G029082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G029082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G029082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G029082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5f5e6baa75f461e2 : q11EdgeS003G029082F00AtanP1 = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G029082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F00AtanP1_exact : (q11EdgeS003G029082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G029082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G029082F00AtanP1 = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f5e6baa75f461e2
  have hBridge2 : q11EdgeS003G029082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G029082F00AtanDown = N3.frac (-112912062567) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112912062567 : Int) * (-112912062567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12749133873134122629489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F00AtanDown ^ 2) = (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) := pow_two q11EdgeS003G029082F00AtanDown
  have hBridge10 : (q11EdgeS003G029082F00AtanDown ^ 2) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12749133873134122629489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12749133873134122629489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F00AtanP0 * (q11EdgeS003G029082F00AtanDown ^ 2)) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12749133873134122629489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12749133873134122629489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F00AtanP0 * (q11EdgeS003G029082F00AtanDown ^ 2)) = q11EdgeS003G029082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F00AtanDown ^ 2) 0 q11EdgeS003G029082F00AtanP0 q11EdgeS003G029082F00AtanP1 q11EdgeS003G029082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f98e3077c35a325d : q11EdgeS003G029082F00AtanP2 = N3.frac (162540414515095874846526066041535043572401121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G029082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F00AtanP2_exact : (q11EdgeS003G029082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G029082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G029082F00AtanP2 = N3.frac (162540414515095874846526066041535043572401121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f98e3077c35a325d
  have hBridge2 : q11EdgeS003G029082F00AtanP1 = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f5e6baa75f461e2
  have hBridge3 : q11EdgeS003G029082F00AtanDown = N3.frac (-112912062567) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112912062567 : Int) * (-112912062567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12749133873134122629489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F00AtanDown ^ 2) = (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) := pow_two q11EdgeS003G029082F00AtanDown
  have hBridge10 : (q11EdgeS003G029082F00AtanDown ^ 2) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12749133873134122629489 : Int) * (12749133873134122629489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (162540414515095874846526066041535043572401121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F00AtanP1 * (q11EdgeS003G029082F00AtanDown ^ 2)) = N3.frac (162540414515095874846526066041535043572401121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (162540414515095874846526066041535043572401121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (162540414515095874846526066041535043572401121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F00AtanP1 * (q11EdgeS003G029082F00AtanDown ^ 2)) = q11EdgeS003G029082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F00AtanDown ^ 2) 1 q11EdgeS003G029082F00AtanP1 q11EdgeS003G029082F00AtanP2 q11EdgeS003G029082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c06d80e641cef3a2 : q11EdgeS003G029082F00AtanP3 = N3.frac (2072249504447670035641410826566922379219899609218142259497971257169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G029082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F00AtanP3_exact : (q11EdgeS003G029082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G029082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G029082F00AtanP3 = N3.frac (2072249504447670035641410826566922379219899609218142259497971257169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c06d80e641cef3a2
  have hBridge2 : q11EdgeS003G029082F00AtanP2 = N3.frac (162540414515095874846526066041535043572401121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f98e3077c35a325d
  have hBridge3 : q11EdgeS003G029082F00AtanDown = N3.frac (-112912062567) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112912062567 : Int) * (-112912062567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12749133873134122629489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F00AtanDown ^ 2) = (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) := pow_two q11EdgeS003G029082F00AtanDown
  have hBridge10 : (q11EdgeS003G029082F00AtanDown ^ 2) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (162540414515095874846526066041535043572401121 : Int) * (12749133873134122629489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2072249504447670035641410826566922379219899609218142259497971257169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F00AtanP2 * (q11EdgeS003G029082F00AtanDown ^ 2)) = N3.frac (2072249504447670035641410826566922379219899609218142259497971257169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2072249504447670035641410826566922379219899609218142259497971257169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2072249504447670035641410826566922379219899609218142259497971257169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F00AtanP2 * (q11EdgeS003G029082F00AtanDown ^ 2)) = q11EdgeS003G029082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F00AtanDown ^ 2) 2 q11EdgeS003G029082F00AtanP2 q11EdgeS003G029082F00AtanP3 q11EdgeS003G029082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4e9be2e120f019b6 : q11EdgeS003G029082F00AtanP4 = N3.frac (26419386350739189759816826756272938775031041991673613474841282112801231675609449322056641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G029082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F00AtanP4_exact : (q11EdgeS003G029082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G029082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G029082F00AtanP4 = N3.frac (26419386350739189759816826756272938775031041991673613474841282112801231675609449322056641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e9be2e120f019b6
  have hBridge2 : q11EdgeS003G029082F00AtanP3 = N3.frac (2072249504447670035641410826566922379219899609218142259497971257169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c06d80e641cef3a2
  have hBridge3 : q11EdgeS003G029082F00AtanDown = N3.frac (-112912062567) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112912062567 : Int) * (-112912062567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12749133873134122629489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F00AtanDown ^ 2) = (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) := pow_two q11EdgeS003G029082F00AtanDown
  have hBridge10 : (q11EdgeS003G029082F00AtanDown ^ 2) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2072249504447670035641410826566922379219899609218142259497971257169 : Int) * (12749133873134122629489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (26419386350739189759816826756272938775031041991673613474841282112801231675609449322056641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F00AtanP3 * (q11EdgeS003G029082F00AtanDown ^ 2)) = N3.frac (26419386350739189759816826756272938775031041991673613474841282112801231675609449322056641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26419386350739189759816826756272938775031041991673613474841282112801231675609449322056641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (26419386350739189759816826756272938775031041991673613474841282112801231675609449322056641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F00AtanP3 * (q11EdgeS003G029082F00AtanDown ^ 2)) = q11EdgeS003G029082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F00AtanDown ^ 2) 3 q11EdgeS003G029082F00AtanP3 q11EdgeS003G029082F00AtanP4 q11EdgeS003G029082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a9fe531cb89a12c7 : q11EdgeS003G029082F00AtanP5 = N3.frac (336824293431626300322302376423200014125542681156412119481931063766167124775529940970639824607390118096314886449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G029082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F00AtanP5_exact : (q11EdgeS003G029082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G029082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G029082F00AtanP5 = N3.frac (336824293431626300322302376423200014125542681156412119481931063766167124775529940970639824607390118096314886449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9fe531cb89a12c7
  have hBridge2 : q11EdgeS003G029082F00AtanP4 = N3.frac (26419386350739189759816826756272938775031041991673613474841282112801231675609449322056641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e9be2e120f019b6
  have hBridge3 : q11EdgeS003G029082F00AtanDown = N3.frac (-112912062567) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112912062567 : Int) * (-112912062567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12749133873134122629489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F00AtanDown ^ 2) = (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) := pow_two q11EdgeS003G029082F00AtanDown
  have hBridge10 : (q11EdgeS003G029082F00AtanDown ^ 2) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26419386350739189759816826756272938775031041991673613474841282112801231675609449322056641 : Int) * (12749133873134122629489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (336824293431626300322302376423200014125542681156412119481931063766167124775529940970639824607390118096314886449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F00AtanP4 * (q11EdgeS003G029082F00AtanDown ^ 2)) = N3.frac (336824293431626300322302376423200014125542681156412119481931063766167124775529940970639824607390118096314886449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (336824293431626300322302376423200014125542681156412119481931063766167124775529940970639824607390118096314886449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (336824293431626300322302376423200014125542681156412119481931063766167124775529940970639824607390118096314886449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F00AtanP4 * (q11EdgeS003G029082F00AtanDown ^ 2)) = q11EdgeS003G029082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F00AtanDown ^ 2) 4 q11EdgeS003G029082F00AtanP4 q11EdgeS003G029082F00AtanP5 q11EdgeS003G029082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_14d47bf143d7cbc0 : q11EdgeS003G029082F00AtanP6 = N3.frac (4294218008683614034827560275238251886058467735396752290990607661270028480550475558164395520951287446970283325001806582508474333894561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G029082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F00AtanP6_exact : (q11EdgeS003G029082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G029082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G029082F00AtanP6 = N3.frac (4294218008683614034827560275238251886058467735396752290990607661270028480550475558164395520951287446970283325001806582508474333894561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_14d47bf143d7cbc0
  have hBridge2 : q11EdgeS003G029082F00AtanP5 = N3.frac (336824293431626300322302376423200014125542681156412119481931063766167124775529940970639824607390118096314886449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9fe531cb89a12c7
  have hBridge3 : q11EdgeS003G029082F00AtanDown = N3.frac (-112912062567) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112912062567 : Int) * (-112912062567 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12749133873134122629489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G029082F00AtanDown ^ 2) = (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanDown) := pow_two q11EdgeS003G029082F00AtanDown
  have hBridge10 : (q11EdgeS003G029082F00AtanDown ^ 2) = N3.frac (12749133873134122629489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (336824293431626300322302376423200014125542681156412119481931063766167124775529940970639824607390118096314886449 : Int) * (12749133873134122629489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4294218008683614034827560275238251886058467735396752290990607661270028480550475558164395520951287446970283325001806582508474333894561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G029082F00AtanP5 * (q11EdgeS003G029082F00AtanDown ^ 2)) = N3.frac (4294218008683614034827560275238251886058467735396752290990607661270028480550475558164395520951287446970283325001806582508474333894561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4294218008683614034827560275238251886058467735396752290990607661270028480550475558164395520951287446970283325001806582508474333894561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4294218008683614034827560275238251886058467735396752290990607661270028480550475558164395520951287446970283325001806582508474333894561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G029082F00AtanP5 * (q11EdgeS003G029082F00AtanDown ^ 2)) = q11EdgeS003G029082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G029082F00AtanDown ^ 2) 5 q11EdgeS003G029082F00AtanP5 q11EdgeS003G029082F00AtanP6 q11EdgeS003G029082F00AtanP5_exact hBridge19
def q11EdgeS003G029082F00AtanSeries : QI := ⟨((-1758015124162879577839151356826571220967620680917736697819482446519613749128527624669606258289778534525756232470684953374092728384273519148729035183529931375687 : Rat) / (5005 * 2 ^ 520)), ((-1758015124146881877205215742478056067654308561324366402728195628860221990841955462447985435187181104374378747682799956633285701235902985468070956748853940517817 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G029082F00AtanShifted : QI := ⟨((233698995757933929646462579827376152873245851982814563905588291422335972314570561371822200930615506563673253342650882260772163332028625064442634332908297698534825025178489961 : Rat) / (477313995361328125 * 2 ^ 520)), ((233698995759459589271353281754319822663208289907464056946027929687622322742254530090812952839442591933951697231257485576933165985807168095671069275593861039690061556588424087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G029082F00AtanPositive : QI := ⟨((2339786890736151180725643232452946672551173133862750005041503439942668472167156764643476596904989336009012394546281747135314524620829731394007127610918910531808262858094466153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2339786890737676840358725594376150437370843579003710564960365224928177592230522670011127923639319119452886221840933925604745621201637493502936128738110552069079454029796813719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G029082F00AtanValue : QI := ⟨((196283696929 : Rat) / 137438953472), ((785134787717 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fed8be0a47e562f4 : q11EdgeS003G029082F00AtanSeries.lo = N3.frac (-1758015124162879577839151356826571220967620680917736697819482446519613749128527624669606258289778534525756232470684953374092728384273519148729035183529931375687) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1e434a923b68569 : q11EdgeS003G029082F00AtanSeries.hi = N3.frac (-1758015124146881877205215742478056067654308561324366402728195628860221990841955462447985435187181104374378747682799956633285701235902985468070956748853940517817) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F00AtanSeries_exact : atser q11EdgeS003G029082F00AtanRatio = q11EdgeS003G029082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G029082F00AtanRatio q11EdgeS003G029082F00AtanDown q11EdgeS003G029082F00AtanUp q11EdgeS003G029082F00AtanH0 q11EdgeS003G029082F00AtanP6 q11EdgeS003G029082F00AtanSeries
    q11EdgeS003G029082F00AtanDown_exact q11EdgeS003G029082F00AtanUp_exact q11EdgeS003G029082F00AtanH0_exact q11EdgeS003G029082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F00AtanDown = N3.frac (-112912062567) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G029082F00AtanUp = N3.frac (-56456031283) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G029082F00AtanH0 = N3.frac (990693379651081863356320923440228627666447026495236854832198272848588474179317111062888991328291400280834192195136554278477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3b7ce7e53ad0d5ac
  have hBridge7 : q11EdgeS003G029082F00AtanP6 = N3.frac (4294218008683614034827560275238251886058467735396752290990607661270028480550475558164395520951287446970283325001806582508474333894561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_14d47bf143d7cbc0
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-112912062567 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112912062566 rfl
  have hBridge11 : q11EdgeS003G029082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-112912062567 : Int) * (990693379651081863356320923440228627666447026495236854832198272848588474179317111062888991328291400280834192195136554278477 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-111861232867875639984527852722414311691858413862221290480297467670029159114170117621666609660635559025717591680090161689800186565470459 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanH0) = N3.frac (-111861232867875639984527852722414311691858413862221290480297467670029159114170117621666609660635559025717591680090161689800186565470459) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G029082F00AtanDown) = N3.frac (112912062567) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-112912062567) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (112912062567 : Int) * (4294218008683614034827560275238251886058467735396752290990607661270028480550475558164395520951287446970283325001806582508474333894561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (484869012472822377208128802853665237790339463959268895248932082658670998477787238825062474733386327571510325382320780232229301796416320412998087 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G029082F00AtanDown) * q11EdgeS003G029082F00AtanP6) = N3.frac (484869012472822377208128802853665237790339463959268895248932082658670998477787238825062474733386327571510325382320780232229301796416320412998087) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (484869012472822377208128802853665237790339463959268895248932082658670998477787238825062474733386327571510325382320780232229301796416320412998087 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (484869012472822377208128802853665237790339463959268895248932082658670998477787238825062474733386327571510325382320780232229301796416320412998087 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G029082F00AtanDown) * q11EdgeS003G029082F00AtanP6) / (13 : Rat)) = N3.frac (484869012472822377208128802853665237790339463959268895248932082658670998477787238825062474733386327571510325382320780232229301796416320412998087) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-111861232867875639984527852722414311691858413862221290480297467670029159114170117621666609660635559025717591680090161689800186565470459 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (484869012472822377208128802853665237790339463959268895248932082658670998477787238825062474733386327571510325382320780232229301796416320412998087 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1758015124162879577839151356826571220967620680917736697819482446519613749128527624669606258289778534525756232470684953374092728384273519148729035183529931375687 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanH0) - (((-q11EdgeS003G029082F00AtanDown) * q11EdgeS003G029082F00AtanP6) / (13 : Rat))) = N3.frac (-1758015124162879577839151356826571220967620680917736697819482446519613749128527624669606258289778534525756232470684953374092728384273519148729035183529931375687) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-111861232867875639984527852722414311691858413862221290480297467670029159114170117621666609660635559025717591680090161689800186565470459 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (484869012472822377208128802853665237790339463959268895248932082658670998477787238825062474733386327571510325382320780232229301796416320412998087 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1758015124162506228699547283596120961789423358684638136432233809470272071424880448000778362115883236420211524998454890423548341383494702586345794616811922848697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanH0) + (((-q11EdgeS003G029082F00AtanDown) * q11EdgeS003G029082F00AtanP6) / (13 : Rat))) = N3.frac (-1758015124162506228699547283596120961789423358684638136432233809470272071424880448000778362115883236420211524998454890423548341383494702586345794616811922848697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-56456031283 : Int) * 1099511627776 - (-112912062567 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G029082F00AtanUp - q11EdgeS003G029082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1758015124162506228699547283596120961789423358684638136432233809470272071424880448000778362115883236420211524998454890423548341383494702586345794616811922848697 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1758015124146881877205215742478056067654308561324366402728195628860221990841955462447985435187181104374378747682799956633285701235902985468070956748853940517817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanH0) + (((-q11EdgeS003G029082F00AtanDown) * q11EdgeS003G029082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G029082F00AtanUp - q11EdgeS003G029082F00AtanDown)) = N3.frac (-1758015124146881877205215742478056067654308561324366402728195628860221990841955462447985435187181104374378747682799956633285701235902985468070956748853940517817) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G029082F00AtanSeries.lo = N3.frac (-1758015124162879577839151356826571220967620680917736697819482446519613749128527624669606258289778534525756232470684953374092728384273519148729035183529931375687) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fed8be0a47e562f4
  have hBridge53 : q11EdgeS003G029082F00AtanSeries.hi = N3.frac (-1758015124146881877205215742478056067654308561324366402728195628860221990841955462447985435187181104374378747682799956633285701235902985468070956748853940517817) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1e434a923b68569
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1758015124162879577839151356826571220967620680917736697819482446519613749128527624669606258289778534525756232470684953374092728384273519148729035183529931375687 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1758015124162879577839151356826571220967620680917736697819482446519613749128527624669606258289778534525756232470684953374092728384273519148729035183529931375687 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanH0) - (((-q11EdgeS003G029082F00AtanDown) * q11EdgeS003G029082F00AtanP6) / (13 : Rat))) = q11EdgeS003G029082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1758015124146881877205215742478056067654308561324366402728195628860221990841955462447985435187181104374378747682799956633285701235902985468070956748853940517817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1758015124146881877205215742478056067654308561324366402728195628860221990841955462447985435187181104374378747682799956633285701235902985468070956748853940517817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G029082F00AtanDown * q11EdgeS003G029082F00AtanH0) + (((-q11EdgeS003G029082F00AtanDown) * q11EdgeS003G029082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G029082F00AtanUp - q11EdgeS003G029082F00AtanDown)) = q11EdgeS003G029082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5f606d78cc8d1e56 : q11EdgeS003G029082F00AtanShifted.lo = N3.frac (233698995757933929646462579827376152873245851982814563905588291422335972314570561371822200930615506563673253342650882260772163332028625064442634332908297698534825025178489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52c4fd57feee01af : q11EdgeS003G029082F00AtanShifted.hi = N3.frac (233698995759459589271353281754319822663208289907464056946027929687622322742254530090812952839442591933951697231257485576933165985807168095671069275593861039690061556588424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F00AtanShifted_exact : atanS q11EdgeS003G029082F00AtanReduced = q11EdgeS003G029082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G029082F00AtanReduced q11EdgeS003G029082F00AtanRatio q11EdgeS003G029082F00AtanIndex q11EdgeS003G029082F00AtanSeries q11EdgeS003G029082F00AtanShifted
    q11EdgeS003G029082F00AtanIndex_exact q11EdgeS003G029082F00AtanRatio_exact q11EdgeS003G029082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G029082F00AtanSeries.lo = N3.frac (-1758015124162879577839151356826571220967620680917736697819482446519613749128527624669606258289778534525756232470684953374092728384273519148729035183529931375687) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fed8be0a47e562f4
  have hBridge9 : q11EdgeS003G029082F00AtanSeries.hi = N3.frac (-1758015124146881877205215742478056067654308561324366402728195628860221990841955462447985435187181104374378747682799956633285701235902985468070956748853940517817) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1e434a923b68569
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1758015124162879577839151356826571220967620680917736697819482446519613749128527624669606258289778534525756232470684953374092728384273519148729035183529931375687 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (233698995757933929646462579827376152873245851982814563905588291422335972314570561371822200930615506563673253342650882260772163332028625064442634332908297698534825025178489961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G029082F00AtanSeries.lo) = N3.frac (233698995757933929646462579827376152873245851982814563905588291422335972314570561371822200930615506563673253342650882260772163332028625064442634332908297698534825025178489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1758015124146881877205215742478056067654308561324366402728195628860221990841955462447985435187181104374378747682799956633285701235902985468070956748853940517817 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (233698995759459589271353281754319822663208289907464056946027929687622322742254530090812952839442591933951697231257485576933165985807168095671069275593861039690061556588424087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G029082F00AtanSeries.hi) = N3.frac (233698995759459589271353281754319822663208289907464056946027929687622322742254530090812952839442591933951697231257485576933165985807168095671069275593861039690061556588424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G029082F00AtanShifted.lo = N3.frac (233698995757933929646462579827376152873245851982814563905588291422335972314570561371822200930615506563673253342650882260772163332028625064442634332908297698534825025178489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f606d78cc8d1e56
  have hBridge21 : q11EdgeS003G029082F00AtanShifted.hi = N3.frac (233698995759459589271353281754319822663208289907464056946027929687622322742254530090812952839442591933951697231257485576933165985807168095671069275593861039690061556588424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52c4fd57feee01af
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (233698995757933929646462579827376152873245851982814563905588291422335972314570561371822200930615506563673253342650882260772163332028625064442634332908297698534825025178489961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (233698995757933929646462579827376152873245851982814563905588291422335972314570561371822200930615506563673253342650882260772163332028625064442634332908297698534825025178489961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G029082F00AtanSeries.lo) = q11EdgeS003G029082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (233698995759459589271353281754319822663208289907464056946027929687622322742254530090812952839442591933951697231257485576933165985807168095671069275593861039690061556588424087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (233698995759459589271353281754319822663208289907464056946027929687622322742254530090812952839442591933951697231257485576933165985807168095671069275593861039690061556588424087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G029082F00AtanSeries.hi) = q11EdgeS003G029082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G029082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a7132f6921958f51 : q11EdgeS003G029082F00AtanPositive.lo = N3.frac (2339786890736151180725643232452946672551173133862750005041503439942668472167156764643476596904989336009012394546281747135314524620829731394007127610918910531808262858094466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e1b1f8d17945914 : q11EdgeS003G029082F00AtanPositive.hi = N3.frac (2339786890737676840358725594376150437370843579003710564960365224928177592230522670011127923639319119452886221840933925604745621201637493502936128738110552069079454029796813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G029082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G029082F00AtanPositive_exact : atanP q11EdgeS003G029082F00AtanMagnitude = q11EdgeS003G029082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G029082F00AtanMagnitude q11EdgeS003G029082F00AtanReduced q11EdgeS003G029082F00AtanShifted q11EdgeS003G029082F00AtanPositive
    q11EdgeS003G029082F00AtanReduced_exact q11EdgeS003G029082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F00AtanMagnitude = N3.frac (14590580511977680935429) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (1 : Int) * 2095497579050000000000 < (14590580511977680935429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12495082932927680935428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G029082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G029082F00AtanShifted.lo = N3.frac (233698995757933929646462579827376152873245851982814563905588291422335972314570561371822200930615506563673253342650882260772163332028625064442634332908297698534825025178489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f606d78cc8d1e56
  have hBridge24 : q11EdgeS003G029082F00AtanShifted.hi = N3.frac (233698995759459589271353281754319822663208289907464056946027929687622322742254530090812952839442591933951697231257485576933165985807168095671069275593861039690061556588424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52c4fd57feee01af
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (233698995759459589271353281754319822663208289907464056946027929687622322742254530090812952839442591933951697231257485576933165985807168095671069275593861039690061556588424087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2339786890736151180725643232452946672551173133862750005041503439942668472167156764643476596904989336009012394546281747135314524620829731394007127610918910531808262858094466153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082F00AtanShifted.hi) = N3.frac (2339786890736151180725643232452946672551173133862750005041503439942668472167156764643476596904989336009012394546281747135314524620829731394007127610918910531808262858094466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (233698995757933929646462579827376152873245851982814563905588291422335972314570561371822200930615506563673253342650882260772163332028625064442634332908297698534825025178489961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2339786890737676840358725594376150437370843579003710564960365224928177592230522670011127923639319119452886221840933925604745621201637493502936128738110552069079454029796813719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082F00AtanShifted.lo) = N3.frac (2339786890737676840358725594376150437370843579003710564960365224928177592230522670011127923639319119452886221840933925604745621201637493502936128738110552069079454029796813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G029082F00AtanPositive.lo = N3.frac (2339786890736151180725643232452946672551173133862750005041503439942668472167156764643476596904989336009012394546281747135314524620829731394007127610918910531808262858094466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7132f6921958f51
  have hBridge46 : q11EdgeS003G029082F00AtanPositive.hi = N3.frac (2339786890737676840358725594376150437370843579003710564960365224928177592230522670011127923639319119452886221840933925604745621201637493502936128738110552069079454029796813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e1b1f8d17945914
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2339786890736151180725643232452946672551173133862750005041503439942668472167156764643476596904989336009012394546281747135314524620829731394007127610918910531808262858094466153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2339786890736151180725643232452946672551173133862750005041503439942668472167156764643476596904989336009012394546281747135314524620829731394007127610918910531808262858094466153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G029082F00AtanShifted.hi) = q11EdgeS003G029082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2339786890737676840358725594376150437370843579003710564960365224928177592230522670011127923639319119452886221840933925604745621201637493502936128738110552069079454029796813719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2339786890737676840358725594376150437370843579003710564960365224928177592230522670011127923639319119452886221840933925604745621201637493502936128738110552069079454029796813719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G029082F00AtanShifted.lo) = q11EdgeS003G029082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G029082F00AtanValue_exact : atanI q11EdgeS003G029082F00AtanArgument = q11EdgeS003G029082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G029082F00AtanArgument q11EdgeS003G029082F00AtanMagnitude q11EdgeS003G029082F00AtanPositive q11EdgeS003G029082F00AtanValue
    q11EdgeS003G029082F00AtanMagnitude_exact q11EdgeS003G029082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F00AtanArgument = N3.frac (14590580511977680935429) (2095497579050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2095497579050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095497579049999999999 rfl
  have hInt7 : (0 : Int) * 2095497579050000000000 ≤ (14590580511977680935429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14590580511977680935429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G029082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G029082F00AtanPositive.lo = N3.frac (2339786890736151180725643232452946672551173133862750005041503439942668472167156764643476596904989336009012394546281747135314524620829731394007127610918910531808262858094466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7132f6921958f51
  have hBridge10 : q11EdgeS003G029082F00AtanPositive.hi = N3.frac (2339786890737676840358725594376150437370843579003710564960365224928177592230522670011127923639319119452886221840933925604745621201637493502936128738110552069079454029796813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e1b1f8d17945914
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1570269575432 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2339786890736151180725643232452946672551173133862750005041503439942668472167156764643476596904989336009012394546281747135314524620829731394007127610918910531808262858094466153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 123813620163163681463510779882852585787451758652457872914511405787646659897279209477156857654885889955102721190361625509010033083121600159938758086891703830328577462766665728 rfl
  have hInt13 : (2339786890736151180725643232452946672551173133862750005041503439942668472167156764643476596904989336009012394546281747135314524620829731394007127610918910531808262858094466153 : Int) * 1099511627776 < ((1570269575432 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1514518379088855324478090663379360789896977585392096054221875923944468305203260405241919823554229140698916064215482190031103203818094039063252169971590984169671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G029082F00AtanPositive.lo) = N3.frac (1570269575432) 1099511627776 := root129_rdn_cert (1570269575432 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1570269575434 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2339786890737676840358725594376150437370843579003710564960365224928177592230522670011127923639319119452886221840933925604745621201637493502936128738110552069079454029796813719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 162962127513667333978442698427973450919077423212007640356173249020398571083025586427046671217057843207199064453163068205507233506206614308968432174951394179257458715938258943 rfl
  have hInt17 : (2339786890737676840358725594376150437370843579003710564960365224928177592230522670011127923639319119452886221840933925604745621201637493502936128738110552069079454029796813719 : Int) * 1099511627776 ≤ (1570269575434 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1475369871738351671963158744834239924765351920832546286780214080711716394017514028292030009992057187446819720952680747334606003395009024914222495883531293820742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G029082F00AtanPositive.hi) = N3.frac (1570269575434) 1099511627776 := root129_rup_cert (1570269575434 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G029082F00AtanValue.lo = N3.frac (196283696929) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G029082F00AtanValue.hi = N3.frac (785134787717) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1570269575432 : Int) * 137438953472 = (196283696929 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G029082F00AtanPositive.lo) = q11EdgeS003G029082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1570269575434 : Int) * 549755813888 = (785134787717 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G029082F00AtanPositive.hi) = q11EdgeS003G029082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G029082F00 : EV := ⟨⟨((786414328497 : Rat) / 1099511627776), ((393207164251 : Rat) / 549755813888)⟩, ⟨((1152509878601 : Rat) / 1099511627776), ((576254939301 : Rat) / 549755813888)⟩, ⟨((196283696929 : Rat) / 137438953472), ((785134787717 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G029082F00AtU_exact : edge q11EdgeS003G029082F00U q11EdgeS003G029082Y = q11EdgeS003G029082F00 := by
  refine q11Edge082_exact q11EdgeS003G029082F00U q11EdgeS003G029082Y q11EdgeS003G029082F00LogArgument q11EdgeS003G029082F00AtanArgument q11EdgeS003G029082F00LogValue q11EdgeS003G029082F00AtanValue q11EdgeS003G029082F00
    q11EdgeS003G029082F00LogArgument_exact q11EdgeS003G029082F00AtanArgument_exact q11EdgeS003G029082F00LogValue_exact q11EdgeS003G029082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G029082F00U = N3.frac (14590580511977680935429) (5167468587700631605000) := rfl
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
  have hInt18 : (0 : Int) * 5167468587700631605000 ≤ (14590580511977680935429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14590580511977680935429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G029082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1033493717540126321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033493717540126320 rfl
  have hInt22 : (0 : Int) * 1033493717540126321 ≤ (419099515810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419099515810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G029082F00LogValue.lo = N3.frac (1152509878601) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G029082F00LogValue.hi = N3.frac (576254939301) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1152509878601 : Int) * (1099511627776 : Int) = (1152509878601 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F00LogValue.lo) = N3.frac (1152509878601) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (576254939301 : Int) * (549755813888 : Int) = (576254939301 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F00LogValue.hi) = N3.frac (576254939301) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G029082F00AtanValue.lo = N3.frac (196283696929) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G029082F00AtanValue.hi = N3.frac (785134787717) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1152509878601 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (52998250825 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F00LogValue.lo) - (1 : Rat)) = N3.frac (52998250825) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (227267671933762770759874458419200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14590580511977680935429 : Int) * (52998250825 : Int) * (227267671933762770759874458419200 : Int) = (30931009826246002040707470839157 : Int) * 5167468587700631605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F00LogValue.lo) - (1 : Rat))) = N3.frac (30931009826246002040707470839157) (227267671933762770759874458419200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1109705429364076029100949504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (419099515810000000 : Int) * (196283696929 : Int) * (1109705429364076029100949504 : Int) = (642675018315161593339765625 : Int) * 1033493717540126321 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G029082Y * q11EdgeS003G029082F00AtanValue.lo) = N3.frac (642675018315161593339765625) (1109705429364076029100949504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (227267671933762770759874458419200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1109705429364076029100949504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (227267671933762770759874458419200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((30931009826246002040707470839157 : Int) * 1109705429364076029100949504 + (642675018315161593339765625 : Int) * 227267671933762770759874458419200) * (227267671933762770759874458419200 : Int) = (162550853577191096356691470839157 : Int) * 227267671933762770759874458419200 * 1109705429364076029100949504 := rfl
  have hBridge57 : ((q11EdgeS003G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F00AtanValue.lo)) = N3.frac (162550853577191096356691470839157) (227267671933762770759874458419200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((576254939301 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (26499125413 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F00LogValue.hi) - (1 : Rat)) = N3.frac (26499125413) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5167468587700631605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14590580511977680935429 : Int) * (26499125413 : Int) * (2840845899172034634498430730240000 : Int) = (386637622835370315764832225957177 : Int) * 5167468587700631605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F00LogValue.hi) - (1 : Rat))) = N3.frac (386637622835370315764832225957177) (2840845899172034634498430730240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1033493717540126321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (419099515810000000 : Int) * (785134787717 : Int) * (4438821717456304116403798016 : Int) = (2570700073263920588326328125 : Int) * 1033493717540126321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G029082Y * q11EdgeS003G029082F00AtanValue.hi) = N3.frac (2570700073263920588326328125) (4438821717456304116403798016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4438821717456304116403798016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2840845899172034634498430730240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((386637622835370315764832225957177 : Int) * 4438821717456304116403798016 + (2570700073263920588326328125 : Int) * 2840845899172034634498430730240000) * (2840845899172034634498430730240000 : Int) = (2031885669724279492293682225957177 : Int) * 2840845899172034634498430730240000 * 4438821717456304116403798016 := rfl
  have hBridge77 : ((q11EdgeS003G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F00AtanValue.hi)) = N3.frac (2031885669724279492293682225957177) (2840845899172034634498430730240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (227267671933762770759874458419200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (786414328497 : Int) * 227267671933762770759874458419200 ≤ (162550853577191096356691470839157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169071991335083562420433617682432 rfl
  have hInt80 : (162550853577191096356691470839157 : Int) * 1099511627776 < ((786414328497 : Int)+1) * 227267671933762770759874458419200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58195680598679208339440840736767 rfl
  have hBridge81 : (rdn ((q11EdgeS003G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F00AtanValue.lo))) = N3.frac (786414328497) 1099511627776 := root129_rdn_cert (786414328497 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2840845899172034634498430730240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((786414328502 : Int)-1) * 2840845899172034634498430730240000 < (2031885669724279492293682225957177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1075296713603020443102048369508351 rfl
  have hInt84 : (2031885669724279492293682225957177 : Int) * 1099511627776 ≤ (786414328502 : Int) * 2840845899172034634498430730240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1765549185569014191396382360731648 rfl
  have hBridge85 : (rup ((q11EdgeS003G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F00AtanValue.hi))) = N3.frac (786414328502) 1099511627776 := root129_rup_cert (786414328502 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G029082F00.g.lo = N3.frac (786414328497) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (786414328497 : Int) * 1099511627776 = (786414328497 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F00AtanValue.lo))) = q11EdgeS003G029082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G029082F00.g.hi = N3.frac (393207164251) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (786414328502 : Int) * 549755813888 = (393207164251 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G029082Y * q11EdgeS003G029082F00AtanValue.hi))) = q11EdgeS003G029082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G029082F00.l.lo = N3.frac (1152509878601) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1152509878601 : Int) * 1099511627776 = (1152509878601 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F00LogValue.lo) = q11EdgeS003G029082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G029082F00.l.hi = N3.frac (576254939301) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (576254939301 : Int) * 549755813888 = (576254939301 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G029082F00LogValue.hi) = q11EdgeS003G029082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G029082F00.a.lo = N3.frac (196283696929) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (196283696929 : Int) * 137438953472 = (196283696929 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G029082F00AtanValue.lo = q11EdgeS003G029082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G029082F00.a.hi = N3.frac (785134787717) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (785134787717 : Int) * 549755813888 = (785134787717 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G029082F00AtanValue.hi = q11EdgeS003G029082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G029082F00_exact : edge (q11EdgeS003G029082X + frequencyEdge 0) q11EdgeS003G029082Y = q11EdgeS003G029082F00 := by
  rw [q11EdgeS003G029082F00U_exact]
  exact q11EdgeS003G029082F00AtU_exact

end Li2Lean.P0.Q11Data
end
