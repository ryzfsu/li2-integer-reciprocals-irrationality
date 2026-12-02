/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G025.Coordinates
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
def q11EdgeS000G025082P01U : Rat := ((5077997616130407965687 : Rat) / 2500956557253602502500)
def q11EdgeS000G025082P01LogArgument : Rat := ((25798600494160148342149622841898621769381969 : Rat) / 6254783701269791932062282014274262506250000)
def q11EdgeS000G025082P01AtanArgument : Rat := ((5077997616130407965687 : Rat) / 111985288025000000000)
theorem q11EdgeS000G025082P01U_exact : q11EdgeS000G025082X - pinnedEdge 1 = q11EdgeS000G025082P01U := by
  have hBridge1 : q11EdgeS000G025082X = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500956557253602502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031712650201017808249 : Int) * 32 - (12 : Int) * 5001913114507205005000) * (2500956557253602502500 : Int) = (5077997616130407965687 : Int) * 5001913114507205005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G025082X - pinnedEdge 1) = N3.frac (5077997616130407965687) (2500956557253602502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G025082P01U = N3.frac (5077997616130407965687) (2500956557253602502500) := rfl
  have hInt9 : (2500956557253602502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500956557253602502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5077997616130407965687 : Int) * 2500956557253602502500 = (5077997616130407965687 : Int) * 2500956557253602502500 := rfl
  have hBridge12 : (q11EdgeS000G025082X - pinnedEdge 1) = q11EdgeS000G025082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G025082P01LogArgument_exact : q11EdgeS000G025082P01U ^ 2 + q11EdgeS000G025082Y ^ 2 = q11EdgeS000G025082P01LogArgument := by
  have hBridge1 : q11EdgeS000G025082P01U = N3.frac (5077997616130407965687) (2500956557253602502500) := rfl
  have hInt2 : (2500956557253602502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500956557253602502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6254783701269791932062282014274262506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5077997616130407965687 : Int) * (5077997616130407965687 : Int) * (6254783701269791932062282014274262506250000 : Int) = (25786059789426106133748997841898621769381969 : Int) * 2500956557253602502500 * 2500956557253602502500 := rfl
  have hBridge6 : (q11EdgeS000G025082P01U * q11EdgeS000G025082P01U) = N3.frac (25786059789426106133748997841898621769381969) (6254783701269791932062282014274262506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P01U ^ 2) = (q11EdgeS000G025082P01U * q11EdgeS000G025082P01U) := pow_two q11EdgeS000G025082P01U
  have hBridge8 : (q11EdgeS000G025082P01U ^ 2) = N3.frac (25786059789426106133748997841898621769381969) (6254783701269791932062282014274262506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt10 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000765392203166709129965122283882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44794115210000000 : Int) * (44794115210000000 : Int) * (1000765392203166709129965122283882001 : Int) = (2006512757446753344100000000000000 : Int) * 1000382622901441001 * 1000382622901441001 := rfl
  have hBridge14 : (q11EdgeS000G025082Y * q11EdgeS000G025082Y) = N3.frac (2006512757446753344100000000000000) (1000765392203166709129965122283882001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G025082Y ^ 2) = (q11EdgeS000G025082Y * q11EdgeS000G025082Y) := pow_two q11EdgeS000G025082Y
  have hBridge16 : (q11EdgeS000G025082Y ^ 2) = N3.frac (2006512757446753344100000000000000) (1000765392203166709129965122283882001) := hBridge15.trans hBridge14
  have hInt17 : (6254783701269791932062282014274262506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000765392203166709129965122283882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6254783701269791932062282014274262506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25786059789426106133748997841898621769381969 : Int) * 1000765392203166709129965122283882001 + (2006512757446753344100000000000000 : Int) * 6254783701269791932062282014274262506250000) * (6254783701269791932062282014274262506250000 : Int) = (25798600494160148342149622841898621769381969 : Int) * 6254783701269791932062282014274262506250000 * 1000765392203166709129965122283882001 := rfl
  have hBridge21 : ((q11EdgeS000G025082P01U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = N3.frac (25798600494160148342149622841898621769381969) (6254783701269791932062282014274262506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G025082P01LogArgument = N3.frac (25798600494160148342149622841898621769381969) (6254783701269791932062282014274262506250000) := rfl
  have hInt23 : (6254783701269791932062282014274262506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6254783701269791932062282014274262506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25798600494160148342149622841898621769381969 : Int) * 6254783701269791932062282014274262506250000 = (25798600494160148342149622841898621769381969 : Int) * 6254783701269791932062282014274262506250000 := rfl
  have hBridge26 : ((q11EdgeS000G025082P01U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = q11EdgeS000G025082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G025082P01AtanArgument_exact : q11EdgeS000G025082P01U / q11EdgeS000G025082Y = q11EdgeS000G025082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G025082P01U = N3.frac (5077997616130407965687) (2500956557253602502500) := rfl
  have hBridge2 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt3 : (2500956557253602502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (111985288025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44794115210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5077997616130407965687 : Int) * 1000382622901441001 * (111985288025000000000 : Int) = (5077997616130407965687 : Int) * 2500956557253602502500 * (44794115210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G025082P01U / q11EdgeS000G025082Y) = N3.frac (5077997616130407965687) (111985288025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G025082P01AtanArgument = N3.frac (5077997616130407965687) (111985288025000000000) := rfl
  have hInt10 : (111985288025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (111985288025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5077997616130407965687 : Int) * 111985288025000000000 = (5077997616130407965687 : Int) * 111985288025000000000 := rfl
  have hBridge13 : (q11EdgeS000G025082P01U / q11EdgeS000G025082Y) = q11EdgeS000G025082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G025082P01LogK : Int := 2
def q11EdgeS000G025082P01LogDown : Rat := ((1133766672775 : Rat) / 1099511627776)
def q11EdgeS000G025082P01LogUp : Rat := ((141720834097 : Rat) / 137438953472)
def q11EdgeS000G025082P01LogY : Rat := ((34255044999 : Rat) / 2233278300551)
theorem q11EdgeS000G025082P01LogK_exact : logRed q11EdgeS000G025082P01LogArgument = q11EdgeS000G025082P01LogK := by
  have hBridge1 : q11EdgeS000G025082P01LogArgument = N3.frac (25798600494160148342149622841898621769381969) (6254783701269791932062282014274262506250000) := rfl
  have hInt2 : (6254783701269791932062282014274262506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (244251512359826877894622602896018324904129 : Int) * 25798600494160148342149622841898621769381969 + (-1007444459859794740055973777000047330026721 : Int) * 6254783701269791932062282014274262506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G025082P01LogArgument.num = (25798600494160148342149622841898621769381969 : Int) ∧ q11EdgeS000G025082P01LogArgument.den = (6254783701269791932062282014274262506250000 : Nat) := N3.canonical hInt2 (244251512359826877894622602896018324904129) (-1007444459859794740055973777000047330026721) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25798600494160148342149622841898621769381969 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25798600494160148342149622841898621769381969 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25798600494160148342149622841898621769381969 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6254783701269791932062282014274262506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6254783701269791932062282014274262506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6254783701269791932062282014274262506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6254783701269791932062282014274262506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25798600494160148342149622841898621769381969 : Int) * 1 * (25019134805079167728249128057097050025000000 : Int) = (25798600494160148342149622841898621769381969 : Int) * 6254783701269791932062282014274262506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G025082P01LogArgument / pow2z (2 : Int)) = N3.frac (25798600494160148342149622841898621769381969) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25019134805079167728249128057097050025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25019134805079167728249128057097050024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25798600494160148342149622841898621769381969 : Int) * 3 ≤ (4 : Int) * 25019134805079167728249128057097050025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22680737737836225886547643702692334791854093 rfl
  have hBridge42 : (q11EdgeS000G025082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25019134805079167728249128057097050025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25019134805079167728249128057097050024999999 rfl
  have hInt45 : (2 : Int) * 25019134805079167728249128057097050025000000 ≤ (25798600494160148342149622841898621769381969 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27357531872322109569950612411501765258145907 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G025082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G025082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G025082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25798600494160148342149622841898621769381969 : Int) - (Nat.log2 6254783701269791932062282014274262506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G025082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G025082P01LogDown_exact : rdn (q11EdgeS000G025082P01LogArgument / pow2z q11EdgeS000G025082P01LogK) = q11EdgeS000G025082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G025082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G025082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P01LogArgument = N3.frac (25798600494160148342149622841898621769381969) (6254783701269791932062282014274262506250000) := rfl
  have hInt10 : (6254783701269791932062282014274262506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25798600494160148342149622841898621769381969 : Int) * 1 * (25019134805079167728249128057097050025000000 : Int) = (25798600494160148342149622841898621769381969 : Int) * 6254783701269791932062282014274262506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P01LogArgument / pow2z q11EdgeS000G025082P01LogK) = N3.frac (25798600494160148342149622841898621769381969) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25019134805079167728249128057097050025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133766672775 : Int) * 25019134805079167728249128057097050025000000 ≤ (25798600494160148342149622841898621769381969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12936519983390308250602083912137443318970944 rfl
  have hInt18 : (25798600494160148342149622841898621769381969 : Int) * 1099511627776 < ((1133766672775 : Int)+1) * 25019134805079167728249128057097050025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12082614821688859477647044144959606706029055 rfl
  have hBridge19 : (rdn (q11EdgeS000G025082P01LogArgument / pow2z q11EdgeS000G025082P01LogK)) = N3.frac (1133766672775) 1099511627776 := root129_rdn_cert (1133766672775 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082P01LogDown = N3.frac (1133766672775) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133766672775 : Int) * 1099511627776 = (1133766672775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G025082P01LogArgument / pow2z q11EdgeS000G025082P01LogK)) = q11EdgeS000G025082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082P01LogUp_exact : rup (q11EdgeS000G025082P01LogArgument / pow2z q11EdgeS000G025082P01LogK) = q11EdgeS000G025082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G025082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G025082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P01LogArgument = N3.frac (25798600494160148342149622841898621769381969) (6254783701269791932062282014274262506250000) := rfl
  have hInt10 : (6254783701269791932062282014274262506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25798600494160148342149622841898621769381969 : Int) * 1 * (25019134805079167728249128057097050025000000 : Int) = (25798600494160148342149622841898621769381969 : Int) * 6254783701269791932062282014274262506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P01LogArgument / pow2z q11EdgeS000G025082P01LogK) = N3.frac (25798600494160148342149622841898621769381969) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25019134805079167728249128057097050025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133766672776 : Int)-1) * 25019134805079167728249128057097050025000000 < (25798600494160148342149622841898621769381969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12936519983390308250602083912137443318970943 rfl
  have hInt18 : (25798600494160148342149622841898621769381969 : Int) * 1099511627776 ≤ (1133766672776 : Int) * 25019134805079167728249128057097050025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12082614821688859477647044144959606706029056 rfl
  have hBridge19 : (rup (q11EdgeS000G025082P01LogArgument / pow2z q11EdgeS000G025082P01LogK)) = N3.frac (1133766672776) 1099511627776 := root129_rup_cert (1133766672776 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082P01LogUp = N3.frac (141720834097) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133766672776 : Int) * 137438953472 = (141720834097 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G025082P01LogArgument / pow2z q11EdgeS000G025082P01LogK)) = q11EdgeS000G025082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082P01LogY_exact : logCoordinate q11EdgeS000G025082P01LogDown = q11EdgeS000G025082P01LogY := by
  have hBridge1 : q11EdgeS000G025082P01LogDown = N3.frac (1133766672775) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1133766672775 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (34255044999 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G025082P01LogDown - (1 : Rat)) = N3.frac (34255044999) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1133766672775 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2233278300551 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G025082P01LogDown + (1 : Rat)) = N3.frac (2233278300551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34255044999 : Int) * 1099511627776 * (2233278300551 : Int) = (34255044999 : Int) * 1099511627776 * (2233278300551 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G025082P01LogDown - (1 : Rat)) / (q11EdgeS000G025082P01LogDown + (1 : Rat))) = N3.frac (34255044999) (2233278300551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G025082P01LogDown = ((q11EdgeS000G025082P01LogDown - (1 : Rat)) / (q11EdgeS000G025082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G025082P01LogDown = N3.frac (34255044999) (2233278300551) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G025082P01LogY = N3.frac (34255044999) (2233278300551) := rfl
  have hInt23 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34255044999 : Int) * 2233278300551 = (34255044999 : Int) * 2233278300551 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G025082P01LogDown = q11EdgeS000G025082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G025082P01LogH0 : Rat := ((169756031219277379418005630089208972148676171646192135546164633276978754144670142789795602659157350883709121123290445533471316 : Rat) / 169742717647003989665755195638016580893900746738980887794363548156775344837432882636373326056441704539388159276136870826490055)
def q11EdgeS000G025082P01LogH1 : Rat := ((34038214455677002383196547672274096530433777883088607107593390439779958358235389750643626714116413783 : Rat) / 102100228377006493895119881528239264445546762464054671401030000066868557349031748295065273486346776165)
def q11EdgeS000G025082P01LogH2 : Rat := ((1364968886373375068084328251153596778025951562199184657196743324336278780576 : Rat) / 6823697507971069535465523404717815236861681037636685539289991371058757494055)
def q11EdgeS000G025082P01LogH3 : Rat := ((273680306679374899007855841401101464483081375584471 : Rat) / 1915411584929054705569440620977438331989842141074477)
def q11EdgeS000G025082P01LogH4 : Rat := ((54873412317802541190129620 : Rat) / 493765664803484306003456499)
def q11EdgeS000G025082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082P01LogP1 : Rat := ((1173408107883514910001 : Rat) / 4987531967711962686903601)
def q11EdgeS000G025082P01LogP2 : Rat := ((1376886587646770565881696152408075129820001 : Rat) / 24875475128948762409992735337369328986881066767201)
def q11EdgeS000G025082P01LogP3 : Rat := ((1615649885580786463940880363039605546903915101896671574844730001 : Rat) / 124067227417655809735736789176687549761121473411576100714363479473795590801)
def q11EdgeS000G025082P01LogP4 : Rat := ((1895816675241568003476126687011302256554868032176638437686045980249914669382659640001 : Rat) / 618789262890948447849211403201450087548768257357907099400181818587082165751707565424638021129374401)
def q11EdgeS000G025082P01LogP5 : Rat := ((2224566657789224377875140235023444993495741048141086840555595355406915920045888689406425090172498574550001 : Rat) / 3086231229945527084831912647963937834434559031617834323533882693759551724316961502479515019208030991625239259566124924118001)
def q11EdgeS000G025082P01LogP6 : Rat := ((2610324552777208392688592927384345430798457807414792261024125722529823691718524528001421675907597361477818437916951922589460001 : Rat) / 15392676919104325483141307876084444019186095252096426546444154568768918483858322553689391045265115497512273679549603470050886583407775220468635821601)
theorem q11EdgeS000G025082P01LogH6_exact : hsum (q11EdgeS000G025082P01LogY ^ 2) 6 0 = q11EdgeS000G025082P01LogH6 := by
  have hBridge1 : q11EdgeS000G025082P01LogY = N3.frac (34255044999) (2233278300551) := rfl
  have hInt2 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34255044999 : Int) * (34255044999 : Int) * (4987531967711962686903601 : Int) = (1173408107883514910001 : Int) * 2233278300551 * 2233278300551 := rfl
  have hBridge6 : (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) = N3.frac (1173408107883514910001) (4987531967711962686903601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P01LogY ^ 2) = (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) := pow_two q11EdgeS000G025082P01LogY
  have hBridge8 : (q11EdgeS000G025082P01LogY ^ 2) = N3.frac (1173408107883514910001) (4987531967711962686903601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G025082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G025082P01LogH5_exact : hsum (q11EdgeS000G025082P01LogY ^ 2) 5 1 = q11EdgeS000G025082P01LogH5 := by
  have hBridge1 : q11EdgeS000G025082P01LogY = N3.frac (34255044999) (2233278300551) := rfl
  have hInt2 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34255044999 : Int) * (34255044999 : Int) * (4987531967711962686903601 : Int) = (1173408107883514910001 : Int) * 2233278300551 * 2233278300551 := rfl
  have hBridge6 : (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) = N3.frac (1173408107883514910001) (4987531967711962686903601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P01LogY ^ 2) = (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) := pow_two q11EdgeS000G025082P01LogY
  have hBridge8 : (q11EdgeS000G025082P01LogY ^ 2) = N3.frac (1173408107883514910001) (4987531967711962686903601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1173408107883514910001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4987531967711962686903601 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G025082P01LogY ^ 2) * q11EdgeS000G025082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082P01LogY ^ 2) * q11EdgeS000G025082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082P01LogY ^ 2) * q11EdgeS000G025082P01LogH6)) = q11EdgeS000G025082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P01LogY ^ 2) 5 0 q11EdgeS000G025082P01LogH6 q11EdgeS000G025082P01LogH5 q11EdgeS000G025082P01LogH6_exact hBridge32
theorem q11EdgeS000G025082P01LogH4_exact : hsum (q11EdgeS000G025082P01LogY ^ 2) 4 2 = q11EdgeS000G025082P01LogH4 := by
  have hBridge1 : q11EdgeS000G025082P01LogY = N3.frac (34255044999) (2233278300551) := rfl
  have hInt2 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34255044999 : Int) * (34255044999 : Int) * (4987531967711962686903601 : Int) = (1173408107883514910001 : Int) * 2233278300551 * 2233278300551 := rfl
  have hBridge6 : (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) = N3.frac (1173408107883514910001) (4987531967711962686903601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P01LogY ^ 2) = (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) := pow_two q11EdgeS000G025082P01LogY
  have hBridge8 : (q11EdgeS000G025082P01LogY ^ 2) = N3.frac (1173408107883514910001) (4987531967711962686903601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P01LogH4 = N3.frac (54873412317802541190129620) (493765664803484306003456499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54862851644831589555939611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1173408107883514910001 : Int) * (1 : Int) * (54862851644831589555939611 : Int) = (1173408107883514910001 : Int) * 4987531967711962686903601 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G025082P01LogY ^ 2) * q11EdgeS000G025082P01LogH5) = N3.frac (1173408107883514910001) (54862851644831589555939611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54862851644831589555939611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493765664803484306003456499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54862851644831589555939611 + (1173408107883514910001 : Int) * 9) * (493765664803484306003456499 : Int) = (54873412317802541190129620 : Int) * 9 * 54862851644831589555939611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082P01LogY ^ 2) * q11EdgeS000G025082P01LogH5)) = N3.frac (54873412317802541190129620) (493765664803484306003456499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493765664803484306003456499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493765664803484306003456499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54873412317802541190129620 : Int) * 493765664803484306003456499 = (54873412317802541190129620 : Int) * 493765664803484306003456499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082P01LogY ^ 2) * q11EdgeS000G025082P01LogH5)) = q11EdgeS000G025082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P01LogY ^ 2) 4 1 q11EdgeS000G025082P01LogH5 q11EdgeS000G025082P01LogH4 q11EdgeS000G025082P01LogH5_exact hBridge32
theorem q11EdgeS000G025082P01LogH3_exact : hsum (q11EdgeS000G025082P01LogY ^ 2) 3 3 = q11EdgeS000G025082P01LogH3 := by
  have hBridge1 : q11EdgeS000G025082P01LogY = N3.frac (34255044999) (2233278300551) := rfl
  have hInt2 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34255044999 : Int) * (34255044999 : Int) * (4987531967711962686903601 : Int) = (1173408107883514910001 : Int) * 2233278300551 * 2233278300551 := rfl
  have hBridge6 : (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) = N3.frac (1173408107883514910001) (4987531967711962686903601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P01LogY ^ 2) = (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) := pow_two q11EdgeS000G025082P01LogY
  have hBridge8 : (q11EdgeS000G025082P01LogY ^ 2) = N3.frac (1173408107883514910001) (4987531967711962686903601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P01LogH3 = N3.frac (273680306679374899007855841401101464483081375584471) (1915411584929054705569440620977438331989842141074477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P01LogH4 = N3.frac (54873412317802541190129620) (493765664803484306003456499) := rfl
  have hInt19 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493765664803484306003456499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (273630226418436386509920088711062618855691734439211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1173408107883514910001 : Int) * (54873412317802541190129620 : Int) * (273630226418436386509920088711062618855691734439211 : Int) = (7154322991216071133678955719835089627091592180 : Int) * 4987531967711962686903601 * 493765664803484306003456499 := rfl
  have hBridge23 : ((q11EdgeS000G025082P01LogY ^ 2) * q11EdgeS000G025082P01LogH4) = N3.frac (7154322991216071133678955719835089627091592180) (273630226418436386509920088711062618855691734439211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (273630226418436386509920088711062618855691734439211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1915411584929054705569440620977438331989842141074477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 273630226418436386509920088711062618855691734439211 + (7154322991216071133678955719835089627091592180 : Int) * 7) * (1915411584929054705569440620977438331989842141074477 : Int) = (273680306679374899007855841401101464483081375584471 : Int) * 7 * 273630226418436386509920088711062618855691734439211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082P01LogY ^ 2) * q11EdgeS000G025082P01LogH4)) = N3.frac (273680306679374899007855841401101464483081375584471) (1915411584929054705569440620977438331989842141074477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1915411584929054705569440620977438331989842141074477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1915411584929054705569440620977438331989842141074477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273680306679374899007855841401101464483081375584471 : Int) * 1915411584929054705569440620977438331989842141074477 = (273680306679374899007855841401101464483081375584471 : Int) * 1915411584929054705569440620977438331989842141074477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082P01LogY ^ 2) * q11EdgeS000G025082P01LogH4)) = q11EdgeS000G025082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P01LogY ^ 2) 3 2 q11EdgeS000G025082P01LogH4 q11EdgeS000G025082P01LogH3 q11EdgeS000G025082P01LogH4_exact hBridge32
theorem q11EdgeS000G025082P01LogH2_exact : hsum (q11EdgeS000G025082P01LogY ^ 2) 2 4 = q11EdgeS000G025082P01LogH2 := by
  have hBridge1 : q11EdgeS000G025082P01LogY = N3.frac (34255044999) (2233278300551) := rfl
  have hInt2 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34255044999 : Int) * (34255044999 : Int) * (4987531967711962686903601 : Int) = (1173408107883514910001 : Int) * 2233278300551 * 2233278300551 := rfl
  have hBridge6 : (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) = N3.frac (1173408107883514910001) (4987531967711962686903601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P01LogY ^ 2) = (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) := pow_two q11EdgeS000G025082P01LogY
  have hBridge8 : (q11EdgeS000G025082P01LogY ^ 2) = N3.frac (1173408107883514910001) (4987531967711962686903601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P01LogH2 = N3.frac (1364968886373375068084328251153596778025951562199184657196743324336278780576) (6823697507971069535465523404717815236861681037636685539289991371058757494055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P01LogH3 = N3.frac (273680306679374899007855841401101464483081375584471) (1915411584929054705569440620977438331989842141074477) := rfl
  have hInt19 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1915411584929054705569440620977438331989842141074477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1364739501594213907093104680943563047372336207527337107857998274211751498811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1173408107883514910001 : Int) * (273680306679374899007855841401101464483081375584471 : Int) * (1364739501594213907093104680943563047372336207527337107857998274211751498811 : Int) = (45876955832232198244714042006746130723070934369509867749010024905456353 : Int) * 4987531967711962686903601 * 1915411584929054705569440620977438331989842141074477 := rfl
  have hBridge23 : ((q11EdgeS000G025082P01LogY ^ 2) * q11EdgeS000G025082P01LogH3) = N3.frac (45876955832232198244714042006746130723070934369509867749010024905456353) (1364739501594213907093104680943563047372336207527337107857998274211751498811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1364739501594213907093104680943563047372336207527337107857998274211751498811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6823697507971069535465523404717815236861681037636685539289991371058757494055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1364739501594213907093104680943563047372336207527337107857998274211751498811 + (45876955832232198244714042006746130723070934369509867749010024905456353 : Int) * 5) * (6823697507971069535465523404717815236861681037636685539289991371058757494055 : Int) = (1364968886373375068084328251153596778025951562199184657196743324336278780576 : Int) * 5 * 1364739501594213907093104680943563047372336207527337107857998274211751498811 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082P01LogY ^ 2) * q11EdgeS000G025082P01LogH3)) = N3.frac (1364968886373375068084328251153596778025951562199184657196743324336278780576) (6823697507971069535465523404717815236861681037636685539289991371058757494055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6823697507971069535465523404717815236861681037636685539289991371058757494055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6823697507971069535465523404717815236861681037636685539289991371058757494055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1364968886373375068084328251153596778025951562199184657196743324336278780576 : Int) * 6823697507971069535465523404717815236861681037636685539289991371058757494055 = (1364968886373375068084328251153596778025951562199184657196743324336278780576 : Int) * 6823697507971069535465523404717815236861681037636685539289991371058757494055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082P01LogY ^ 2) * q11EdgeS000G025082P01LogH3)) = q11EdgeS000G025082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P01LogY ^ 2) 2 3 q11EdgeS000G025082P01LogH3 q11EdgeS000G025082P01LogH2 q11EdgeS000G025082P01LogH3_exact hBridge32
theorem q11EdgeS000G025082P01LogH1_exact : hsum (q11EdgeS000G025082P01LogY ^ 2) 1 5 = q11EdgeS000G025082P01LogH1 := by
  have hBridge1 : q11EdgeS000G025082P01LogY = N3.frac (34255044999) (2233278300551) := rfl
  have hInt2 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34255044999 : Int) * (34255044999 : Int) * (4987531967711962686903601 : Int) = (1173408107883514910001 : Int) * 2233278300551 * 2233278300551 := rfl
  have hBridge6 : (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) = N3.frac (1173408107883514910001) (4987531967711962686903601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P01LogY ^ 2) = (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) := pow_two q11EdgeS000G025082P01LogY
  have hBridge8 : (q11EdgeS000G025082P01LogY ^ 2) = N3.frac (1173408107883514910001) (4987531967711962686903601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P01LogH1 = N3.frac (34038214455677002383196547672274096530433777883088607107593390439779958358235389750643626714116413783) (102100228377006493895119881528239264445546762464054671401030000066868557349031748295065273486346776165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P01LogH2 = N3.frac (1364968886373375068084328251153596778025951562199184657196743324336278780576) (6823697507971069535465523404717815236861681037636685539289991371058757494055) := rfl
  have hInt19 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6823697507971069535465523404717815236861681037636685539289991371058757494055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34033409459002164631706627176079754815182254154684890467010000022289519116343916098355091162115592055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1173408107883514910001 : Int) * (1364968886373375068084328251153596778025951562199184657196743324336278780576 : Int) * (34033409459002164631706627176079754815182254154684890467010000022289519116343916098355091162115592055 : Int) = (1601665558279250496640165398113905083841242801238880194463472496813080630491217429511850666940576 : Int) * 4987531967711962686903601 * 6823697507971069535465523404717815236861681037636685539289991371058757494055 := rfl
  have hBridge23 : ((q11EdgeS000G025082P01LogY ^ 2) * q11EdgeS000G025082P01LogH2) = N3.frac (1601665558279250496640165398113905083841242801238880194463472496813080630491217429511850666940576) (34033409459002164631706627176079754815182254154684890467010000022289519116343916098355091162115592055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34033409459002164631706627176079754815182254154684890467010000022289519116343916098355091162115592055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102100228377006493895119881528239264445546762464054671401030000066868557349031748295065273486346776165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34033409459002164631706627176079754815182254154684890467010000022289519116343916098355091162115592055 + (1601665558279250496640165398113905083841242801238880194463472496813080630491217429511850666940576 : Int) * 3) * (102100228377006493895119881528239264445546762464054671401030000066868557349031748295065273486346776165 : Int) = (34038214455677002383196547672274096530433777883088607107593390439779958358235389750643626714116413783 : Int) * 3 * 34033409459002164631706627176079754815182254154684890467010000022289519116343916098355091162115592055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082P01LogY ^ 2) * q11EdgeS000G025082P01LogH2)) = N3.frac (34038214455677002383196547672274096530433777883088607107593390439779958358235389750643626714116413783) (102100228377006493895119881528239264445546762464054671401030000066868557349031748295065273486346776165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102100228377006493895119881528239264445546762464054671401030000066868557349031748295065273486346776165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102100228377006493895119881528239264445546762464054671401030000066868557349031748295065273486346776165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34038214455677002383196547672274096530433777883088607107593390439779958358235389750643626714116413783 : Int) * 102100228377006493895119881528239264445546762464054671401030000066868557349031748295065273486346776165 = (34038214455677002383196547672274096530433777883088607107593390439779958358235389750643626714116413783 : Int) * 102100228377006493895119881528239264445546762464054671401030000066868557349031748295065273486346776165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082P01LogY ^ 2) * q11EdgeS000G025082P01LogH2)) = q11EdgeS000G025082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P01LogY ^ 2) 1 4 q11EdgeS000G025082P01LogH2 q11EdgeS000G025082P01LogH1 q11EdgeS000G025082P01LogH2_exact hBridge32
theorem q11EdgeS000G025082P01LogH0_exact : hsum (q11EdgeS000G025082P01LogY ^ 2) 0 6 = q11EdgeS000G025082P01LogH0 := by
  have hBridge1 : q11EdgeS000G025082P01LogY = N3.frac (34255044999) (2233278300551) := rfl
  have hInt2 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34255044999 : Int) * (34255044999 : Int) * (4987531967711962686903601 : Int) = (1173408107883514910001 : Int) * 2233278300551 * 2233278300551 := rfl
  have hBridge6 : (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) = N3.frac (1173408107883514910001) (4987531967711962686903601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P01LogY ^ 2) = (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) := pow_two q11EdgeS000G025082P01LogY
  have hBridge8 : (q11EdgeS000G025082P01LogY ^ 2) = N3.frac (1173408107883514910001) (4987531967711962686903601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P01LogH0 = N3.frac (169756031219277379418005630089208972148676171646192135546164633276978754144670142789795602659157350883709121123290445533471316) (169742717647003989665755195638016580893900746738980887794363548156775344837432882636373326056441704539388159276136870826490055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P01LogH1 = N3.frac (34038214455677002383196547672274096530433777883088607107593390439779958358235389750643626714116413783) (102100228377006493895119881528239264445546762464054671401030000066868557349031748295065273486346776165) := rfl
  have hInt19 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102100228377006493895119881528239264445546762464054671401030000066868557349031748295065273486346776165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (169742717647003989665755195638016580893900746738980887794363548156775344837432882636373326056441704539388159276136870826490055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1173408107883514910001 : Int) * (34038214455677002383196547672274096530433777883088607107593390439779958358235389750643626714116413783 : Int) * (169742717647003989665755195638016580893900746738980887794363548156775344837432882636373326056441704539388159276136870826490055 : Int) = (13313572273389752250434451192391254775424907211247751801085120203409307237260153422276602715646344320961847153574706981261 : Int) * 4987531967711962686903601 * 102100228377006493895119881528239264445546762464054671401030000066868557349031748295065273486346776165 := rfl
  have hBridge23 : ((q11EdgeS000G025082P01LogY ^ 2) * q11EdgeS000G025082P01LogH1) = N3.frac (13313572273389752250434451192391254775424907211247751801085120203409307237260153422276602715646344320961847153574706981261) (169742717647003989665755195638016580893900746738980887794363548156775344837432882636373326056441704539388159276136870826490055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169742717647003989665755195638016580893900746738980887794363548156775344837432882636373326056441704539388159276136870826490055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (169742717647003989665755195638016580893900746738980887794363548156775344837432882636373326056441704539388159276136870826490055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 169742717647003989665755195638016580893900746738980887794363548156775344837432882636373326056441704539388159276136870826490055 + (13313572273389752250434451192391254775424907211247751801085120203409307237260153422276602715646344320961847153574706981261 : Int) * 1) * (169742717647003989665755195638016580893900746738980887794363548156775344837432882636373326056441704539388159276136870826490055 : Int) = (169756031219277379418005630089208972148676171646192135546164633276978754144670142789795602659157350883709121123290445533471316 : Int) * 1 * 169742717647003989665755195638016580893900746738980887794363548156775344837432882636373326056441704539388159276136870826490055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082P01LogY ^ 2) * q11EdgeS000G025082P01LogH1)) = N3.frac (169756031219277379418005630089208972148676171646192135546164633276978754144670142789795602659157350883709121123290445533471316) (169742717647003989665755195638016580893900746738980887794363548156775344837432882636373326056441704539388159276136870826490055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (169742717647003989665755195638016580893900746738980887794363548156775344837432882636373326056441704539388159276136870826490055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (169742717647003989665755195638016580893900746738980887794363548156775344837432882636373326056441704539388159276136870826490055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (169756031219277379418005630089208972148676171646192135546164633276978754144670142789795602659157350883709121123290445533471316 : Int) * 169742717647003989665755195638016580893900746738980887794363548156775344837432882636373326056441704539388159276136870826490055 = (169756031219277379418005630089208972148676171646192135546164633276978754144670142789795602659157350883709121123290445533471316 : Int) * 169742717647003989665755195638016580893900746738980887794363548156775344837432882636373326056441704539388159276136870826490055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082P01LogY ^ 2) * q11EdgeS000G025082P01LogH1)) = q11EdgeS000G025082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P01LogY ^ 2) 0 5 q11EdgeS000G025082P01LogH1 q11EdgeS000G025082P01LogH0 q11EdgeS000G025082P01LogH1_exact hBridge32
theorem q11EdgeS000G025082P01LogP0_exact : (q11EdgeS000G025082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G025082P01LogP0 := by
  have hBridge1 : q11EdgeS000G025082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G025082P01LogP1_exact : (q11EdgeS000G025082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G025082P01LogP1 := by
  have hBridge1 : q11EdgeS000G025082P01LogP1 = N3.frac (1173408107883514910001) (4987531967711962686903601) := rfl
  have hBridge2 : q11EdgeS000G025082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082P01LogY = N3.frac (34255044999) (2233278300551) := rfl
  have hInt4 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34255044999 : Int) * (34255044999 : Int) * (4987531967711962686903601 : Int) = (1173408107883514910001 : Int) * 2233278300551 * 2233278300551 := rfl
  have hBridge8 : (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) = N3.frac (1173408107883514910001) (4987531967711962686903601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P01LogY ^ 2) = (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) := pow_two q11EdgeS000G025082P01LogY
  have hBridge10 : (q11EdgeS000G025082P01LogY ^ 2) = N3.frac (1173408107883514910001) (4987531967711962686903601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1173408107883514910001 : Int) * (4987531967711962686903601 : Int) = (1173408107883514910001 : Int) * 1 * 4987531967711962686903601 := rfl
  have hBridge15 : (q11EdgeS000G025082P01LogP0 * (q11EdgeS000G025082P01LogY ^ 2)) = N3.frac (1173408107883514910001) (4987531967711962686903601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1173408107883514910001 : Int) * 4987531967711962686903601 = (1173408107883514910001 : Int) * 4987531967711962686903601 := rfl
  have hBridge19 : (q11EdgeS000G025082P01LogP0 * (q11EdgeS000G025082P01LogY ^ 2)) = q11EdgeS000G025082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P01LogY ^ 2) 0 q11EdgeS000G025082P01LogP0 q11EdgeS000G025082P01LogP1 q11EdgeS000G025082P01LogP0_exact hBridge19
theorem q11EdgeS000G025082P01LogP2_exact : (q11EdgeS000G025082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G025082P01LogP2 := by
  have hBridge1 : q11EdgeS000G025082P01LogP2 = N3.frac (1376886587646770565881696152408075129820001) (24875475128948762409992735337369328986881066767201) := rfl
  have hBridge2 : q11EdgeS000G025082P01LogP1 = N3.frac (1173408107883514910001) (4987531967711962686903601) := rfl
  have hBridge3 : q11EdgeS000G025082P01LogY = N3.frac (34255044999) (2233278300551) := rfl
  have hInt4 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34255044999 : Int) * (34255044999 : Int) * (4987531967711962686903601 : Int) = (1173408107883514910001 : Int) * 2233278300551 * 2233278300551 := rfl
  have hBridge8 : (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) = N3.frac (1173408107883514910001) (4987531967711962686903601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P01LogY ^ 2) = (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) := pow_two q11EdgeS000G025082P01LogY
  have hBridge10 : (q11EdgeS000G025082P01LogY ^ 2) = N3.frac (1173408107883514910001) (4987531967711962686903601) := hBridge9.trans hBridge8
  have hInt11 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24875475128948762409992735337369328986881066767201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1173408107883514910001 : Int) * (1173408107883514910001 : Int) * (24875475128948762409992735337369328986881066767201 : Int) = (1376886587646770565881696152408075129820001 : Int) * 4987531967711962686903601 * 4987531967711962686903601 := rfl
  have hBridge15 : (q11EdgeS000G025082P01LogP1 * (q11EdgeS000G025082P01LogY ^ 2)) = N3.frac (1376886587646770565881696152408075129820001) (24875475128948762409992735337369328986881066767201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24875475128948762409992735337369328986881066767201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24875475128948762409992735337369328986881066767201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1376886587646770565881696152408075129820001 : Int) * 24875475128948762409992735337369328986881066767201 = (1376886587646770565881696152408075129820001 : Int) * 24875475128948762409992735337369328986881066767201 := rfl
  have hBridge19 : (q11EdgeS000G025082P01LogP1 * (q11EdgeS000G025082P01LogY ^ 2)) = q11EdgeS000G025082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P01LogY ^ 2) 1 q11EdgeS000G025082P01LogP1 q11EdgeS000G025082P01LogP2 q11EdgeS000G025082P01LogP1_exact hBridge19
theorem q11EdgeS000G025082P01LogP3_exact : (q11EdgeS000G025082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G025082P01LogP3 := by
  have hBridge1 : q11EdgeS000G025082P01LogP3 = N3.frac (1615649885580786463940880363039605546903915101896671574844730001) (124067227417655809735736789176687549761121473411576100714363479473795590801) := rfl
  have hBridge2 : q11EdgeS000G025082P01LogP2 = N3.frac (1376886587646770565881696152408075129820001) (24875475128948762409992735337369328986881066767201) := rfl
  have hBridge3 : q11EdgeS000G025082P01LogY = N3.frac (34255044999) (2233278300551) := rfl
  have hInt4 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34255044999 : Int) * (34255044999 : Int) * (4987531967711962686903601 : Int) = (1173408107883514910001 : Int) * 2233278300551 * 2233278300551 := rfl
  have hBridge8 : (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) = N3.frac (1173408107883514910001) (4987531967711962686903601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P01LogY ^ 2) = (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) := pow_two q11EdgeS000G025082P01LogY
  have hBridge10 : (q11EdgeS000G025082P01LogY ^ 2) = N3.frac (1173408107883514910001) (4987531967711962686903601) := hBridge9.trans hBridge8
  have hInt11 : (24875475128948762409992735337369328986881066767201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124067227417655809735736789176687549761121473411576100714363479473795590801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1376886587646770565881696152408075129820001 : Int) * (1173408107883514910001 : Int) * (124067227417655809735736789176687549761121473411576100714363479473795590801 : Int) = (1615649885580786463940880363039605546903915101896671574844730001 : Int) * 24875475128948762409992735337369328986881066767201 * 4987531967711962686903601 := rfl
  have hBridge15 : (q11EdgeS000G025082P01LogP2 * (q11EdgeS000G025082P01LogY ^ 2)) = N3.frac (1615649885580786463940880363039605546903915101896671574844730001) (124067227417655809735736789176687549761121473411576100714363479473795590801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124067227417655809735736789176687549761121473411576100714363479473795590801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124067227417655809735736789176687549761121473411576100714363479473795590801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1615649885580786463940880363039605546903915101896671574844730001 : Int) * 124067227417655809735736789176687549761121473411576100714363479473795590801 = (1615649885580786463940880363039605546903915101896671574844730001 : Int) * 124067227417655809735736789176687549761121473411576100714363479473795590801 := rfl
  have hBridge19 : (q11EdgeS000G025082P01LogP2 * (q11EdgeS000G025082P01LogY ^ 2)) = q11EdgeS000G025082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P01LogY ^ 2) 2 q11EdgeS000G025082P01LogP2 q11EdgeS000G025082P01LogP3 q11EdgeS000G025082P01LogP2_exact hBridge19
theorem q11EdgeS000G025082P01LogP4_exact : (q11EdgeS000G025082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G025082P01LogP4 := by
  have hBridge1 : q11EdgeS000G025082P01LogP4 = N3.frac (1895816675241568003476126687011302256554868032176638437686045980249914669382659640001) (618789262890948447849211403201450087548768257357907099400181818587082165751707565424638021129374401) := rfl
  have hBridge2 : q11EdgeS000G025082P01LogP3 = N3.frac (1615649885580786463940880363039605546903915101896671574844730001) (124067227417655809735736789176687549761121473411576100714363479473795590801) := rfl
  have hBridge3 : q11EdgeS000G025082P01LogY = N3.frac (34255044999) (2233278300551) := rfl
  have hInt4 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34255044999 : Int) * (34255044999 : Int) * (4987531967711962686903601 : Int) = (1173408107883514910001 : Int) * 2233278300551 * 2233278300551 := rfl
  have hBridge8 : (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) = N3.frac (1173408107883514910001) (4987531967711962686903601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P01LogY ^ 2) = (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) := pow_two q11EdgeS000G025082P01LogY
  have hBridge10 : (q11EdgeS000G025082P01LogY ^ 2) = N3.frac (1173408107883514910001) (4987531967711962686903601) := hBridge9.trans hBridge8
  have hInt11 : (124067227417655809735736789176687549761121473411576100714363479473795590801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (618789262890948447849211403201450087548768257357907099400181818587082165751707565424638021129374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1615649885580786463940880363039605546903915101896671574844730001 : Int) * (1173408107883514910001 : Int) * (618789262890948447849211403201450087548768257357907099400181818587082165751707565424638021129374401 : Int) = (1895816675241568003476126687011302256554868032176638437686045980249914669382659640001 : Int) * 124067227417655809735736789176687549761121473411576100714363479473795590801 * 4987531967711962686903601 := rfl
  have hBridge15 : (q11EdgeS000G025082P01LogP3 * (q11EdgeS000G025082P01LogY ^ 2)) = N3.frac (1895816675241568003476126687011302256554868032176638437686045980249914669382659640001) (618789262890948447849211403201450087548768257357907099400181818587082165751707565424638021129374401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (618789262890948447849211403201450087548768257357907099400181818587082165751707565424638021129374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (618789262890948447849211403201450087548768257357907099400181818587082165751707565424638021129374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1895816675241568003476126687011302256554868032176638437686045980249914669382659640001 : Int) * 618789262890948447849211403201450087548768257357907099400181818587082165751707565424638021129374401 = (1895816675241568003476126687011302256554868032176638437686045980249914669382659640001 : Int) * 618789262890948447849211403201450087548768257357907099400181818587082165751707565424638021129374401 := rfl
  have hBridge19 : (q11EdgeS000G025082P01LogP3 * (q11EdgeS000G025082P01LogY ^ 2)) = q11EdgeS000G025082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P01LogY ^ 2) 3 q11EdgeS000G025082P01LogP3 q11EdgeS000G025082P01LogP4 q11EdgeS000G025082P01LogP3_exact hBridge19
theorem q11EdgeS000G025082P01LogP5_exact : (q11EdgeS000G025082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G025082P01LogP5 := by
  have hBridge1 : q11EdgeS000G025082P01LogP5 = N3.frac (2224566657789224377875140235023444993495741048141086840555595355406915920045888689406425090172498574550001) (3086231229945527084831912647963937834434559031617834323533882693759551724316961502479515019208030991625239259566124924118001) := rfl
  have hBridge2 : q11EdgeS000G025082P01LogP4 = N3.frac (1895816675241568003476126687011302256554868032176638437686045980249914669382659640001) (618789262890948447849211403201450087548768257357907099400181818587082165751707565424638021129374401) := rfl
  have hBridge3 : q11EdgeS000G025082P01LogY = N3.frac (34255044999) (2233278300551) := rfl
  have hInt4 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34255044999 : Int) * (34255044999 : Int) * (4987531967711962686903601 : Int) = (1173408107883514910001 : Int) * 2233278300551 * 2233278300551 := rfl
  have hBridge8 : (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) = N3.frac (1173408107883514910001) (4987531967711962686903601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P01LogY ^ 2) = (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) := pow_two q11EdgeS000G025082P01LogY
  have hBridge10 : (q11EdgeS000G025082P01LogY ^ 2) = N3.frac (1173408107883514910001) (4987531967711962686903601) := hBridge9.trans hBridge8
  have hInt11 : (618789262890948447849211403201450087548768257357907099400181818587082165751707565424638021129374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3086231229945527084831912647963937834434559031617834323533882693759551724316961502479515019208030991625239259566124924118001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1895816675241568003476126687011302256554868032176638437686045980249914669382659640001 : Int) * (1173408107883514910001 : Int) * (3086231229945527084831912647963937834434559031617834323533882693759551724316961502479515019208030991625239259566124924118001 : Int) = (2224566657789224377875140235023444993495741048141086840555595355406915920045888689406425090172498574550001 : Int) * 618789262890948447849211403201450087548768257357907099400181818587082165751707565424638021129374401 * 4987531967711962686903601 := rfl
  have hBridge15 : (q11EdgeS000G025082P01LogP4 * (q11EdgeS000G025082P01LogY ^ 2)) = N3.frac (2224566657789224377875140235023444993495741048141086840555595355406915920045888689406425090172498574550001) (3086231229945527084831912647963937834434559031617834323533882693759551724316961502479515019208030991625239259566124924118001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3086231229945527084831912647963937834434559031617834323533882693759551724316961502479515019208030991625239259566124924118001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3086231229945527084831912647963937834434559031617834323533882693759551724316961502479515019208030991625239259566124924118001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2224566657789224377875140235023444993495741048141086840555595355406915920045888689406425090172498574550001 : Int) * 3086231229945527084831912647963937834434559031617834323533882693759551724316961502479515019208030991625239259566124924118001 = (2224566657789224377875140235023444993495741048141086840555595355406915920045888689406425090172498574550001 : Int) * 3086231229945527084831912647963937834434559031617834323533882693759551724316961502479515019208030991625239259566124924118001 := rfl
  have hBridge19 : (q11EdgeS000G025082P01LogP4 * (q11EdgeS000G025082P01LogY ^ 2)) = q11EdgeS000G025082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P01LogY ^ 2) 4 q11EdgeS000G025082P01LogP4 q11EdgeS000G025082P01LogP5 q11EdgeS000G025082P01LogP4_exact hBridge19
theorem q11EdgeS000G025082P01LogP6_exact : (q11EdgeS000G025082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G025082P01LogP6 := by
  have hBridge1 : q11EdgeS000G025082P01LogP6 = N3.frac (2610324552777208392688592927384345430798457807414792261024125722529823691718524528001421675907597361477818437916951922589460001) (15392676919104325483141307876084444019186095252096426546444154568768918483858322553689391045265115497512273679549603470050886583407775220468635821601) := rfl
  have hBridge2 : q11EdgeS000G025082P01LogP5 = N3.frac (2224566657789224377875140235023444993495741048141086840555595355406915920045888689406425090172498574550001) (3086231229945527084831912647963937834434559031617834323533882693759551724316961502479515019208030991625239259566124924118001) := rfl
  have hBridge3 : q11EdgeS000G025082P01LogY = N3.frac (34255044999) (2233278300551) := rfl
  have hInt4 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34255044999 : Int) * (34255044999 : Int) * (4987531967711962686903601 : Int) = (1173408107883514910001 : Int) * 2233278300551 * 2233278300551 := rfl
  have hBridge8 : (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) = N3.frac (1173408107883514910001) (4987531967711962686903601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P01LogY ^ 2) = (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) := pow_two q11EdgeS000G025082P01LogY
  have hBridge10 : (q11EdgeS000G025082P01LogY ^ 2) = N3.frac (1173408107883514910001) (4987531967711962686903601) := hBridge9.trans hBridge8
  have hInt11 : (3086231229945527084831912647963937834434559031617834323533882693759551724316961502479515019208030991625239259566124924118001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15392676919104325483141307876084444019186095252096426546444154568768918483858322553689391045265115497512273679549603470050886583407775220468635821601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2224566657789224377875140235023444993495741048141086840555595355406915920045888689406425090172498574550001 : Int) * (1173408107883514910001 : Int) * (15392676919104325483141307876084444019186095252096426546444154568768918483858322553689391045265115497512273679549603470050886583407775220468635821601 : Int) = (2610324552777208392688592927384345430798457807414792261024125722529823691718524528001421675907597361477818437916951922589460001 : Int) * 3086231229945527084831912647963937834434559031617834323533882693759551724316961502479515019208030991625239259566124924118001 * 4987531967711962686903601 := rfl
  have hBridge15 : (q11EdgeS000G025082P01LogP5 * (q11EdgeS000G025082P01LogY ^ 2)) = N3.frac (2610324552777208392688592927384345430798457807414792261024125722529823691718524528001421675907597361477818437916951922589460001) (15392676919104325483141307876084444019186095252096426546444154568768918483858322553689391045265115497512273679549603470050886583407775220468635821601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15392676919104325483141307876084444019186095252096426546444154568768918483858322553689391045265115497512273679549603470050886583407775220468635821601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15392676919104325483141307876084444019186095252096426546444154568768918483858322553689391045265115497512273679549603470050886583407775220468635821601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2610324552777208392688592927384345430798457807414792261024125722529823691718524528001421675907597361477818437916951922589460001 : Int) * 15392676919104325483141307876084444019186095252096426546444154568768918483858322553689391045265115497512273679549603470050886583407775220468635821601 = (2610324552777208392688592927384345430798457807414792261024125722529823691718524528001421675907597361477818437916951922589460001 : Int) * 15392676919104325483141307876084444019186095252096426546444154568768918483858322553689391045265115497512273679549603470050886583407775220468635821601 := rfl
  have hBridge19 : (q11EdgeS000G025082P01LogP5 * (q11EdgeS000G025082P01LogY ^ 2)) = q11EdgeS000G025082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P01LogY ^ 2) 5 q11EdgeS000G025082P01LogP5 q11EdgeS000G025082P01LogP6 q11EdgeS000G025082P01LogP5_exact hBridge19
def q11EdgeS000G025082P01LogPositive : QI := ⟨((1557979040551 : Rat) / 1099511627776), ((1557979040553 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G025082P01LogPositive_exact : logPos q11EdgeS000G025082P01LogArgument q11EdgeS000G025082P01LogK = q11EdgeS000G025082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G025082P01LogArgument q11EdgeS000G025082P01LogK q11EdgeS000G025082P01LogDown q11EdgeS000G025082P01LogUp q11EdgeS000G025082P01LogY q11EdgeS000G025082P01LogH0 q11EdgeS000G025082P01LogP6 q11EdgeS000G025082P01LogPositive
    q11EdgeS000G025082P01LogDown_exact q11EdgeS000G025082P01LogUp_exact q11EdgeS000G025082P01LogY_exact q11EdgeS000G025082P01LogH0_exact q11EdgeS000G025082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P01LogDown = N3.frac (1133766672775) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G025082P01LogUp = N3.frac (141720834097) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G025082P01LogY = N3.frac (34255044999) (2233278300551) := rfl
  have hBridge7 : q11EdgeS000G025082P01LogH0 = N3.frac (169756031219277379418005630089208972148676171646192135546164633276978754144670142789795602659157350883709121123290445533471316) (169742717647003989665755195638016580893900746738980887794363548156775344837432882636373326056441704539388159276136870826490055) := rfl
  have hBridge8 : q11EdgeS000G025082P01LogP6 = N3.frac (2610324552777208392688592927384345430798457807414792261024125722529823691718524528001421675907597361477818437916951922589460001) (15392676919104325483141307876084444019186095252096426546444154568768918483858322553689391045265115497512273679549603470050886583407775220468635821601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1133766672775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1133766672774 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G025082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2233278300551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2233278300550 rfl
  have hInt15 : (0 : Int) * 2233278300551 ≤ (34255044999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34255044999 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G025082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169742717647003989665755195638016580893900746738980887794363548156775344837432882636373326056441704539388159276136870826490055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (379082727997609307557454529836468197947090276118501092279065443584225690634839099503684858113317536619926450589543057207854720822702520305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34255044999 : Int) * (169756031219277379418005630089208972148676171646192135546164633276978754144670142789795602659157350883709121123290445533471316 : Int) * (379082727997609307557454529836468197947090276118501092279065443584225690634839099503684858113317536619926450589543057207854720822702520305 : Int) = (5815000488267995468226579289541201725267439978019359510133776954765240053992633497276203767101759113943088360105055638695818490255748684 : Int) * 2233278300551 * 169742717647003989665755195638016580893900746738980887794363548156775344837432882636373326056441704539388159276136870826490055 := rfl
  have hBridge21 : (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogH0) = N3.frac (5815000488267995468226579289541201725267439978019359510133776954765240053992633497276203767101759113943088360105055638695818490255748684) (379082727997609307557454529836468197947090276118501092279065443584225690634839099503684858113317536619926450589543057207854720822702520305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (379082727997609307557454529836468197947090276118501092279065443584225690634839099503684858113317536619926450589543057207854720822702520305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (379082727997609307557454529836468197947090276118501092279065443584225690634839099503684858113317536619926450589543057207854720822702520305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5815000488267995468226579289541201725267439978019359510133776954765240053992633497276203767101759113943088360105055638695818490255748684 : Int) * (379082727997609307557454529836468197947090276118501092279065443584225690634839099503684858113317536619926450589543057207854720822702520305 : Int) = (11630000976535990936453158579082403450534879956038719020267553909530480107985266994552407534203518227886176720210111277391636980511497368 : Int) * 1 * 379082727997609307557454529836468197947090276118501092279065443584225690634839099503684858113317536619926450589543057207854720822702520305 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogH0)) = N3.frac (11630000976535990936453158579082403450534879956038719020267553909530480107985266994552407534203518227886176720210111277391636980511497368) (379082727997609307557454529836468197947090276118501092279065443584225690634839099503684858113317536619926450589543057207854720822702520305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15392676919104325483141307876084444019186095252096426546444154568768918483858322553689391045265115497512273679549603470050886583407775220468635821601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34376131350827910520062982054489338435335618842811517397622803587368212531861366118161037688687754653528943431328546000701176414483762958608004357462402896002151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34255044999 : Int) * (2610324552777208392688592927384345430798457807414792261024125722529823691718524528001421675907597361477818437916951922589460001 : Int) * (34376131350827910520062982054489338435335618842811517397622803587368212531861366118161037688687754653528943431328546000701176414483762958608004357462402896002151 : Int) = (89416785017377823913148213321543892100161212692796584759618380449892498679354361348573935044188741783396339731197075933221516937365584999 : Int) * 2233278300551 * 15392676919104325483141307876084444019186095252096426546444154568768918483858322553689391045265115497512273679549603470050886583407775220468635821601 := rfl
  have hBridge31 : (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogP6) = N3.frac (89416785017377823913148213321543892100161212692796584759618380449892498679354361348573935044188741783396339731197075933221516937365584999) (34376131350827910520062982054489338435335618842811517397622803587368212531861366118161037688687754653528943431328546000701176414483762958608004357462402896002151) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2233278300551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (34255044999 : Int) * (34255044999 : Int) * (4987531967711962686903601 : Int) = (1173408107883514910001 : Int) * 2233278300551 * 2233278300551 := rfl
  have hBridge36 : (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) = N3.frac (1173408107883514910001) (4987531967711962686903601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G025082P01LogY ^ 2) = (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogY) := pow_two q11EdgeS000G025082P01LogY
  have hBridge38 : (q11EdgeS000G025082P01LogY ^ 2) = N3.frac (1173408107883514910001) (4987531967711962686903601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4987531967711962686903601 - (1173408107883514910001 : Int) * 1) * (4987531967711962686903601 : Int) = (4986358559604079171993600 : Int) * 1 * 4987531967711962686903601 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G025082P01LogY ^ 2)) = N3.frac (4986358559604079171993600) (4987531967711962686903601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34376131350827910520062982054489338435335618842811517397622803587368212531861366118161037688687754653528943431328546000701176414483762958608004357462402896002151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4987531967711962686903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34368043737253528776782685420600178989230456779971240310484016855912917254332760654889715590061637825650417153639604289928646941373357631244492137270768933273600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4986358559604079171993600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (89416785017377823913148213321543892100161212692796584759618380449892498679354361348573935044188741783396339731197075933221516937365584999 : Int) * 4987531967711962686903601 * (34368043737253528776782685420600178989230456779971240310484016855912917254332760654889715590061637825650417153639604289928646941373357631244492137270768933273600 : Int) = (89416785017377823913148213321543892100161212692796584759618380449892498679354361348573935044188741783396339731197075933221516937365584999 : Int) * 34376131350827910520062982054489338435335618842811517397622803587368212531861366118161037688687754653528943431328546000701176414483762958608004357462402896002151 * (4986358559604079171993600 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogP6) / ((1 : Rat) - (q11EdgeS000G025082P01LogY ^ 2))) = N3.frac (89416785017377823913148213321543892100161212692796584759618380449892498679354361348573935044188741783396339731197075933221516937365584999) (34368043737253528776782685420600178989230456779971240310484016855912917254332760654889715590061637825650417153639604289928646941373357631244492137270768933273600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34368043737253528776782685420600178989230456779971240310484016855912917254332760654889715590061637825650417153639604289928646941373357631244492137270768933273600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17184021868626764388391342710300089494615228389985620155242008427956458627166380327444857795030818912825208576819802144964323470686678815622246068635384466636800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (89416785017377823913148213321543892100161212692796584759618380449892498679354361348573935044188741783396339731197075933221516937365584999 : Int) * (17184021868626764388391342710300089494615228389985620155242008427956458627166380327444857795030818912825208576819802144964323470686678815622246068635384466636800 : Int) = (89416785017377823913148213321543892100161212692796584759618380449892498679354361348573935044188741783396339731197075933221516937365584999 : Int) * 1 * 34368043737253528776782685420600178989230456779971240310484016855912917254332760654889715590061637825650417153639604289928646941373357631244492137270768933273600 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogP6) / ((1 : Rat) - (q11EdgeS000G025082P01LogY ^ 2)))) = N3.frac (89416785017377823913148213321543892100161212692796584759618380449892498679354361348573935044188741783396339731197075933221516937365584999) (17184021868626764388391342710300089494615228389985620155242008427956458627166380327444857795030818912825208576819802144964323470686678815622246068635384466636800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G025082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G025082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G025082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G025082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((141720834097 : Int) * 1099511627776 - (1133766672775 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G025082P01LogUp - q11EdgeS000G025082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133766672775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1133766672775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1133766672775 : Int) = (1 : Int) * 1099511627776 * (1133766672775 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G025082P01LogUp - q11EdgeS000G025082P01LogDown) / q11EdgeS000G025082P01LogDown) = N3.frac (1) (1133766672775) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (379082727997609307557454529836468197947090276118501092279065443584225690634839099503684858113317536619926450589543057207854720822702520305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17184021868626764388391342710300089494615228389985620155242008427956458627166380327444857795030818912825208576819802144964323470686678815622246068635384466636800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1562183806238796762581031155481826317692293489998692741385637129814223511560580029767714345002801719347746234256345649542211224607879892329295097148671315148800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((11630000976535990936453158579082403450534879956038719020267553909530480107985266994552407534203518227886176720210111277391636980511497368 : Int) * 17184021868626764388391342710300089494615228389985620155242008427956458627166380327444857795030818912825208576819802144964323470686678815622246068635384466636800 - (89416785017377823913148213321543892100161212692796584759618380449892498679354361348573935044188741783396339731197075933221516937365584999 : Int) * 379082727997609307557454529836468197947090276118501092279065443584225690634839099503684858113317536619926450589543057207854720822702520305) * (1562183806238796762581031155481826317692293489998692741385637129814223511560580029767714345002801719347746234256345649542211224607879892329295097148671315148800 : Int) = (47926739601284328874140840796596865752461801714569228390790112997826645385051938255958951329714140932964871236463522571487410587511774458856840772729946692971 : Int) * 379082727997609307557454529836468197947090276118501092279065443584225690634839099503684858113317536619926450589543057207854720822702520305 * 17184021868626764388391342710300089494615228389985620155242008427956458627166380327444857795030818912825208576819802144964323470686678815622246068635384466636800 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogP6) / ((1 : Rat) - (q11EdgeS000G025082P01LogY ^ 2))))) = N3.frac (47926739601284328874140840796596865752461801714569228390790112997826645385051938255958951329714140932964871236463522571487410587511774458856840772729946692971) (1562183806238796762581031155481826317692293489998692741385637129814223511560580029767714345002801719347746234256345649542211224607879892329295097148671315148800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G025082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1562183806238796762581031155481826317692293489998692741385637129814223511560580029767714345002801719347746234256345649542211224607879892329295097148671315148800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (29796291470313964130039809331547285417409772682165007426941626163753957968913651080469405078941378008799481091620362273067688457639310690484907095883776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((47926739601284328874140840796596865752461801714569228390790112997826645385051938255958951329714140932964871236463522571487410587511774458856840772729946692971 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1562183806238796762581031155481826317692293489998692741385637129814223511560580029767714345002801719347746234256345649542211224607879892329295097148671315148800) * (29796291470313964130039809331547285417409772682165007426941626163753957968913651080469405078941378008799481091620362273067688457639310690484907095883776000000000000000000000 : Int) = (42220560860117646856836376782450914921784077238567417573051892377228882507093376000754241571707536845435618351772709119165868233629980046906003538875287026030782104317746559 : Int) * 1562183806238796762581031155481826317692293489998692741385637129814223511560580029767714345002801719347746234256345649542211224607879892329295097148671315148800 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogP6) / ((1 : Rat) - (q11EdgeS000G025082P01LogY ^ 2))))) + ((q11EdgeS000G025082P01LogK : Rat) * L2.lo)) = N3.frac (42220560860117646856836376782450914921784077238567417573051892377228882507093376000754241571707536845435618351772709119165868233629980046906003538875287026030782104317746559) (29796291470313964130039809331547285417409772682165007426941626163753957968913651080469405078941378008799481091620362273067688457639310690484907095883776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (379082727997609307557454529836468197947090276118501092279065443584225690634839099503684858113317536619926450589543057207854720822702520305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17184021868626764388391342710300089494615228389985620155242008427956458627166380327444857795030818912825208576819802144964323470686678815622246068635384466636800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (17184021868626764388391342710300089494615228389985620155242008427956458627166380327444857795030818912825208576819802144964323470686678815622246068635384466636800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((11630000976535990936453158579082403450534879956038719020267553909530480107985266994552407534203518227886176720210111277391636980511497368 : Int) * 17184021868626764388391342710300089494615228389985620155242008427956458627166380327444857795030818912825208576819802144964323470686678815622246068635384466636800 + (89416785017377823913148213321543892100161212692796584759618380449892498679354361348573935044188741783396339731197075933221516937365584999 : Int) * 379082727997609307557454529836468197947090276118501092279065443584225690634839099503684858113317536619926450589543057207854720822702520305) * (17184021868626764388391342710300089494615228389985620155242008427956458627166380327444857795030818912825208576819802144964323470686678815622246068635384466636800 : Int) = (527194135614127617615728082332600278924906115286904600082891565401478692405090557576448249624214258985310731471187125769928309142091913199291691533904144792679 : Int) * 379082727997609307557454529836468197947090276118501092279065443584225690634839099503684858113317536619926450589543057207854720822702520305 * 17184021868626764388391342710300089494615228389985620155242008427956458627166380327444857795030818912825208576819802144964323470686678815622246068635384466636800 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogP6) / ((1 : Rat) - (q11EdgeS000G025082P01LogY ^ 2))))) = N3.frac (527194135614127617615728082332600278924906115286904600082891565401478692405090557576448249624214258985310731471187125769928309142091913199291691533904144792679) (17184021868626764388391342710300089494615228389985620155242008427956458627166380327444857795030818912825208576819802144964323470686678815622246068635384466636800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (17184021868626764388391342710300089494615228389985620155242008427956458627166380327444857795030818912825208576819802144964323470686678815622246068635384466636800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133766672775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1562183806238796762581031155481826317692293489998692741385637129814223511560580029767714345002801719347746234256345649542211224607879892329295097148671315148800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((527194135614127617615728082332600278924906115286904600082891565401478692405090557576448249624214258985310731471187125769928309142091913199291691533904144792679 : Int) * 1133766672775 + (1 : Int) * 17184021868626764388391342710300089494615228389985620155242008427956458627166380327444857795030818912825208576819802144964323470686678815622246068635384466636800) * (1562183806238796762581031155481826317692293489998692741385637129814223511560580029767714345002801719347746234256345649542211224607879892329295097148671315148800 : Int) = (47926739602662199509933687017968570972490968852236492936520305730848440570787814275103459840585251881488735472430372824456644704403885774033775891498618921621 : Int) * 17184021868626764388391342710300089494615228389985620155242008427956458627166380327444857795030818912825208576819802144964323470686678815622246068635384466636800 * 1133766672775 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogP6) / ((1 : Rat) - (q11EdgeS000G025082P01LogY ^ 2))))) + ((q11EdgeS000G025082P01LogUp - q11EdgeS000G025082P01LogDown) / q11EdgeS000G025082P01LogDown)) = N3.frac (47926739602662199509933687017968570972490968852236492936520305730848440570787814275103459840585251881488735472430372824456644704403885774033775891498618921621) (1562183806238796762581031155481826317692293489998692741385637129814223511560580029767714345002801719347746234256345649542211224607879892329295097148671315148800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G025082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1562183806238796762581031155481826317692293489998692741385637129814223511560580029767714345002801719347746234256345649542211224607879892329295097148671315148800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (29796291470313964130039809331547285417409772682165007426941626163753957968913651080469405078941378008799481091620362273067688457639310690484907095883776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((47926739602662199509933687017968570972490968852236492936520305730848440570787814275103459840585251881488735472430372824456644704403885774033775891498618921621 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1562183806238796762581031155481826317692293489998692741385637129814223511560580029767714345002801719347746234256345649542211224607879892329295097148671315148800) * (29796291470313964130039809331547285417409772682165007426941626163753957968913651080469405078941378008799481091620362273067688457639310690484907095883776000000000000000000000 : Int) = (42220560860143927653629689119064556636742100871544539253905064292531524960640036429350222321486136985207257087085599242374195080428014764737831800593740090249467067435295361 : Int) * 1562183806238796762581031155481826317692293489998692741385637129814223511560580029767714345002801719347746234256345649542211224607879892329295097148671315148800 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogP6) / ((1 : Rat) - (q11EdgeS000G025082P01LogY ^ 2))))) + ((q11EdgeS000G025082P01LogUp - q11EdgeS000G025082P01LogDown) / q11EdgeS000G025082P01LogDown)) + ((q11EdgeS000G025082P01LogK : Rat) * L2.hi)) = N3.frac (42220560860143927653629689119064556636742100871544539253905064292531524960640036429350222321486136985207257087085599242374195080428014764737831800593740090249467067435295361) (29796291470313964130039809331547285417409772682165007426941626163753957968913651080469405078941378008799481091620362273067688457639310690484907095883776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (29796291470313964130039809331547285417409772682165007426941626163753957968913651080469405078941378008799481091620362273067688457639310690484907095883776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1557979040551 : Int) * 29796291470313964130039809331547285417409772682165007426941626163753957968913651080469405078941378008799481091620362273067688457639310690484907095883776000000000000000000000 ≤ (42220560860117646856836376782450914921784077238567417573051892377228882507093376000754241571707536845435618351772709119165868233629980046906003538875287026030782104317746559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25933600366043129963642505566667291604924241570689620914984592658818918900400934645627939809186463297351438658388210186558950665347901304206240363318739800776157010312822784 rfl
  have hInt114 : (42220560860117646856836376782450914921784077238567417573051892377228882507093376000754241571707536845435618351772709119165868233629980046906003538875287026030782104317746559 : Int) * 1099511627776 < ((1557979040551 : Int)+1) * 29796291470313964130039809331547285417409772682165007426941626163753957968913651080469405078941378008799481091620362273067688457639310690484907095883776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3862691104270834166397303764879993812485531111475386511957033504935039068512716434841465269754914711448042433232152086508737792291409386278666732565036199223842989687177215 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogP6) / ((1 : Rat) - (q11EdgeS000G025082P01LogY ^ 2))))) + ((q11EdgeS000G025082P01LogK : Rat) * L2.lo))) = N3.frac (1557979040551) 1099511627776 := root129_rdn_cert (1557979040551 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (29796291470313964130039809331547285417409772682165007426941626163753957968913651080469405078941378008799481091620362273067688457639310690484907095883776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1557979040553 : Int)-1) * 29796291470313964130039809331547285417409772682165007426941626163753957968913651080469405078941378008799481091620362273067688457639310690484907095883776000000000000000000000 < (42220560860143927653629689119064556636742100871544539253905064292531524960640036429350222321486136985207257087085599242374195080428014764737831800593740090249467067435295361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25033350557194294094449941855872778394066721170616838535218974268276033145779896005388126021180708071441789610588494793839788328742936077858208923176329232286763928451547135 rfl
  have hInt118 : (42220560860143927653629689119064556636742100871544539253905064292531524960640036429350222321486136985207257087085599242374195080428014764737831800593740090249467067435295361 : Int) * 1099511627776 ≤ (1557979040553 : Int) * 29796291470313964130039809331547285417409772682165007426941626163753957968913651080469405078941378008799481091620362273067688457639310690484907095883776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4762940913119670035589867475674507023343051511548168891722651895477924823133755075081279057760669937357691481031867479227900128896374612626698172707446767713236071548452864 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogP6) / ((1 : Rat) - (q11EdgeS000G025082P01LogY ^ 2))))) + ((q11EdgeS000G025082P01LogUp - q11EdgeS000G025082P01LogDown) / q11EdgeS000G025082P01LogDown)) + ((q11EdgeS000G025082P01LogK : Rat) * L2.hi))) = N3.frac (1557979040553) 1099511627776 := root129_rup_cert (1557979040553 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G025082P01LogPositive.lo = N3.frac (1557979040551) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G025082P01LogPositive.hi = N3.frac (1557979040553) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1557979040551 : Int) * 1099511627776 = (1557979040551 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogP6) / ((1 : Rat) - (q11EdgeS000G025082P01LogY ^ 2))))) + ((q11EdgeS000G025082P01LogK : Rat) * L2.lo))) = q11EdgeS000G025082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1557979040553 : Int) * 1099511627776 = (1557979040553 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082P01LogY * q11EdgeS000G025082P01LogP6) / ((1 : Rat) - (q11EdgeS000G025082P01LogY ^ 2))))) + ((q11EdgeS000G025082P01LogUp - q11EdgeS000G025082P01LogDown) / q11EdgeS000G025082P01LogDown)) + ((q11EdgeS000G025082P01LogK : Rat) * L2.hi))) = q11EdgeS000G025082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G025082P01LogValue : QI := ⟨((1557979040551 : Rat) / 1099511627776), ((1557979040553 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G025082P01LogValue_exact : logI q11EdgeS000G025082P01LogArgument = q11EdgeS000G025082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G025082P01LogArgument q11EdgeS000G025082P01LogK q11EdgeS000G025082P01LogPositive q11EdgeS000G025082P01LogValue q11EdgeS000G025082P01LogK_exact q11EdgeS000G025082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P01LogArgument = N3.frac (25798600494160148342149622841898621769381969) (6254783701269791932062282014274262506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6254783701269791932062282014274262506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6254783701269791932062282014274262506249999 rfl
  have hInt7 : (0 : Int) * 6254783701269791932062282014274262506250000 < (25798600494160148342149622841898621769381969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25798600494160148342149622841898621769381968 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G025082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082P01LogPositive.lo = N3.frac (1557979040551) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G025082P01LogPositive.hi = N3.frac (1557979040553) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G025082P01LogValue.lo = N3.frac (1557979040551) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G025082P01LogValue.hi = N3.frac (1557979040553) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1557979040551 : Int) * 1099511627776 = (1557979040551 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G025082P01LogPositive.lo = q11EdgeS000G025082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1557979040553 : Int) * 1099511627776 = (1557979040553 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G025082P01LogPositive.hi = q11EdgeS000G025082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G025082P01AtanMagnitude : Rat := ((5077997616130407965687 : Rat) / 111985288025000000000)
def q11EdgeS000G025082P01AtanReduced : Rat := ((111985288025000000000 : Rat) / 5077997616130407965687)
def q11EdgeS000G025082P01AtanRatio : Rat := ((111985288025000000000 : Rat) / 5077997616130407965687)
def q11EdgeS000G025082P01AtanDown : Rat := ((6061893665 : Rat) / 274877906944)
def q11EdgeS000G025082P01AtanUp : Rat := ((24247574661 : Rat) / 1099511627776)
def q11EdgeS000G025082P01AtanIndex : Nat := 0
theorem q11EdgeS000G025082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G025082P01AtanArgument = q11EdgeS000G025082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G025082P01AtanArgument = N3.frac (5077997616130407965687) (111985288025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (111985288025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111985288024999999999 rfl
  have hInt5 : (0 : Int) * 111985288025000000000 ≤ (5077997616130407965687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5077997616130407965687 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G025082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G025082P01AtanMagnitude = N3.frac (5077997616130407965687) (111985288025000000000) := rfl
  have hInt8 : (111985288025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111985288025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5077997616130407965687 : Int) * 111985288025000000000 = (5077997616130407965687 : Int) * 111985288025000000000 := rfl
  have hBridge11 : q11EdgeS000G025082P01AtanArgument = q11EdgeS000G025082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G025082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G025082P01AtanMagnitude = q11EdgeS000G025082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G025082P01AtanMagnitude = N3.frac (5077997616130407965687) (111985288025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (111985288025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111985288024999999999 rfl
  have hInt5 : (1 : Int) * 111985288025000000000 < (5077997616130407965687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4966012328105407965686 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G025082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (111985288025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5077997616130407965687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5077997616130407965687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 111985288025000000000 * (5077997616130407965687 : Int) = (111985288025000000000 : Int) * 1 * (5077997616130407965687 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G025082P01AtanMagnitude) = N3.frac (111985288025000000000) (5077997616130407965687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G025082P01AtanReduced = N3.frac (111985288025000000000) (5077997616130407965687) := rfl
  have hInt14 : (5077997616130407965687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5077997616130407965687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (111985288025000000000 : Int) * 5077997616130407965687 = (111985288025000000000 : Int) * 5077997616130407965687 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G025082P01AtanMagnitude) = q11EdgeS000G025082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G025082P01AtanIndex_exact : atIdx q11EdgeS000G025082P01AtanReduced = q11EdgeS000G025082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G025082P01AtanReduced = N3.frac (111985288025000000000) (5077997616130407965687) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5077997616130407965687 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5077997616130407965686 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (111985288025000000000 : Int) * 8 < (1 : Int) * 5077997616130407965687 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4182115311930407965686 rfl
  have hBridge13 : q11EdgeS000G025082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G025082P01AtanIndex]
theorem q11EdgeS000G025082P01AtanRatio_exact : (q11EdgeS000G025082P01AtanReduced - (q11EdgeS000G025082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G025082P01AtanReduced * ((q11EdgeS000G025082P01AtanIndex : Rat) / 4)) = q11EdgeS000G025082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G025082P01AtanReduced = N3.frac (111985288025000000000) (5077997616130407965687) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G025082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G025082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G025082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G025082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5077997616130407965687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5077997616130407965687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((111985288025000000000 : Int) * 1 - (0 : Int) * 5077997616130407965687) * (5077997616130407965687 : Int) = (111985288025000000000 : Int) * 5077997616130407965687 * 1 := rfl
  have hBridge16 : (q11EdgeS000G025082P01AtanReduced - ((q11EdgeS000G025082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (111985288025000000000) (5077997616130407965687) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5077997616130407965687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111985288025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5077997616130407965687 * 1 := rfl
  have hBridge22 : (q11EdgeS000G025082P01AtanReduced * ((q11EdgeS000G025082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G025082P01AtanReduced * ((q11EdgeS000G025082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5077997616130407965687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5077997616130407965687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (111985288025000000000 : Int) * 1 * (5077997616130407965687 : Int) = (111985288025000000000 : Int) * 5077997616130407965687 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082P01AtanReduced - ((q11EdgeS000G025082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082P01AtanReduced * ((q11EdgeS000G025082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (111985288025000000000) (5077997616130407965687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G025082P01AtanRatio = N3.frac (111985288025000000000) (5077997616130407965687) := rfl
  have hInt35 : (5077997616130407965687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5077997616130407965687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (111985288025000000000 : Int) * 5077997616130407965687 = (111985288025000000000 : Int) * 5077997616130407965687 := rfl
  have hBridge38 : ((q11EdgeS000G025082P01AtanReduced - ((q11EdgeS000G025082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082P01AtanReduced * ((q11EdgeS000G025082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G025082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G025082P01AtanDown_exact : rdn q11EdgeS000G025082P01AtanRatio = q11EdgeS000G025082P01AtanDown := by
  have hBridge1 : q11EdgeS000G025082P01AtanRatio = N3.frac (111985288025000000000) (5077997616130407965687) := rfl
  have hInt2 : 0 < (5077997616130407965687 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24247574660 : Int) * 5077997616130407965687 ≤ (111985288025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2907862738145749308580 rfl
  have hInt4 : (111985288025000000000 : Int) * 1099511627776 < ((24247574660 : Int)+1) * 5077997616130407965687 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2170134877984658657106 rfl
  have hBridge5 : (rdn q11EdgeS000G025082P01AtanRatio) = N3.frac (24247574660) 1099511627776 := root129_rdn_cert (24247574660 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082P01AtanDown = N3.frac (6061893665) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24247574660 : Int) * 274877906944 = (6061893665 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G025082P01AtanRatio) = q11EdgeS000G025082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G025082P01AtanUp_exact : rup q11EdgeS000G025082P01AtanRatio = q11EdgeS000G025082P01AtanUp := by
  have hBridge1 : q11EdgeS000G025082P01AtanRatio = N3.frac (111985288025000000000) (5077997616130407965687) := rfl
  have hInt2 : 0 < (5077997616130407965687 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24247574661 : Int)-1) * 5077997616130407965687 < (111985288025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2907862738145749308579 rfl
  have hInt4 : (111985288025000000000 : Int) * 1099511627776 ≤ (24247574661 : Int) * 5077997616130407965687 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2170134877984658657107 rfl
  have hBridge5 : (rup q11EdgeS000G025082P01AtanRatio) = N3.frac (24247574661) 1099511627776 := root129_rup_cert (24247574661 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082P01AtanUp = N3.frac (24247574661) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24247574661 : Int) * 1099511627776 = (24247574661 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G025082P01AtanRatio) = q11EdgeS000G025082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G025082P01AtanH0 : Rat := ((1706322813499280978239790311437888379978988008819260447851795271497330559943933796860120643690680132004564769502196993 : Rat) / (693 * 2 ^ 380))
def q11EdgeS000G025082P01AtanH1 : Rat := ((7526688788019257592787469839157612910219732939579051368604663013999178466816090701930574024511 : Rat) / (693 * 2 ^ 304))
def q11EdgeS000G025082P01AtanH2 : Rat := ((298828083967521473080873069397506947312900021874580358162021131329728133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G025082P01AtanH3 : Rat := ((564976381560153742154334399017208449749116217279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G025082P01AtanH4 : Rat := ((830805781991805653420471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G025082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082P01AtanP1 : Rat := ((36746554805767132225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G025082P01AtanP2 : Rat := ((1350309290093247520722876674100633450625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G025082P01AtanP3 : Rat := ((49619214333148029350820964350142925170011242816012383890625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G025082P01AtanP4 : Rat := ((1823335178912130087011830877245738801301402897858440824172013533884694312890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G025082P01AtanP5 : Rat := ((67001286081177807694389297447240597736922232387952190977941857514573554644286247974895756337890625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G025082P01AtanP6 : Rat := ((2462066431038882835060942471887692202527660284319086324274503840721311675015714672217757567378107475360747011962890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G025082P01AtanH6_exact : hsum (-q11EdgeS000G025082P01AtanDown ^ 2) 6 0 = q11EdgeS000G025082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G025082P01AtanDown = N3.frac (6061893665) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6061893665 : Int) * (6061893665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36746554805767132225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P01AtanDown ^ 2) = (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) := pow_two q11EdgeS000G025082P01AtanDown
  have hBridge8 : (q11EdgeS000G025082P01AtanDown ^ 2) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P01AtanDown ^ 2)) = N3.frac (-36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G025082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G025082P01AtanH5_exact : hsum (-q11EdgeS000G025082P01AtanDown ^ 2) 5 1 = q11EdgeS000G025082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G025082P01AtanDown = N3.frac (6061893665) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6061893665 : Int) * (6061893665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36746554805767132225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P01AtanDown ^ 2) = (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) := pow_two q11EdgeS000G025082P01AtanDown
  have hBridge8 : (q11EdgeS000G025082P01AtanDown ^ 2) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P01AtanDown ^ 2)) = N3.frac (-36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-36746554805767132225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P01AtanDown ^ 2)) * q11EdgeS000G025082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082P01AtanDown ^ 2)) * q11EdgeS000G025082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082P01AtanDown ^ 2)) * q11EdgeS000G025082P01AtanH6)) = q11EdgeS000G025082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P01AtanDown ^ 2) 5 0 q11EdgeS000G025082P01AtanH6 q11EdgeS000G025082P01AtanH5 q11EdgeS000G025082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0d48389691dd9c54 : q11EdgeS000G025082P01AtanH4 = N3.frac (830805781991805653420471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G025082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P01AtanH4_exact : hsum (-q11EdgeS000G025082P01AtanDown ^ 2) 4 2 = q11EdgeS000G025082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G025082P01AtanDown = N3.frac (6061893665) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6061893665 : Int) * (6061893665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36746554805767132225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P01AtanDown ^ 2) = (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) := pow_two q11EdgeS000G025082P01AtanDown
  have hBridge8 : (q11EdgeS000G025082P01AtanDown ^ 2) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P01AtanDown ^ 2)) = N3.frac (-36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P01AtanH4 = N3.frac (830805781991805653420471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0d48389691dd9c54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-36746554805767132225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-36746554805767132225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P01AtanDown ^ 2)) * q11EdgeS000G025082P01AtanH5) = N3.frac (-36746554805767132225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-36746554805767132225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830805781991805653420471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082P01AtanDown ^ 2)) * q11EdgeS000G025082P01AtanH5)) = N3.frac (830805781991805653420471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830805781991805653420471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830805781991805653420471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082P01AtanDown ^ 2)) * q11EdgeS000G025082P01AtanH5)) = q11EdgeS000G025082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P01AtanDown ^ 2) 4 1 q11EdgeS000G025082P01AtanH5 q11EdgeS000G025082P01AtanH4 q11EdgeS000G025082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_83643eebd51e9b6a : q11EdgeS000G025082P01AtanH3 = N3.frac (564976381560153742154334399017208449749116217279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G025082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P01AtanH3_exact : hsum (-q11EdgeS000G025082P01AtanDown ^ 2) 3 3 = q11EdgeS000G025082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G025082P01AtanDown = N3.frac (6061893665) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6061893665 : Int) * (6061893665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36746554805767132225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P01AtanDown ^ 2) = (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) := pow_two q11EdgeS000G025082P01AtanDown
  have hBridge8 : (q11EdgeS000G025082P01AtanDown ^ 2) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P01AtanDown ^ 2)) = N3.frac (-36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P01AtanH3 = N3.frac (564976381560153742154334399017208449749116217279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_83643eebd51e9b6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P01AtanH4 = N3.frac (830805781991805653420471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0d48389691dd9c54
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-36746554805767132225 : Int) * (830805781991805653420471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-30529250200910106392406412113089179778777975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P01AtanDown ^ 2)) * q11EdgeS000G025082P01AtanH4) = N3.frac (-30529250200910106392406412113089179778777975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-30529250200910106392406412113089179778777975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564976381560153742154334399017208449749116217279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082P01AtanDown ^ 2)) * q11EdgeS000G025082P01AtanH4)) = N3.frac (564976381560153742154334399017208449749116217279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564976381560153742154334399017208449749116217279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564976381560153742154334399017208449749116217279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082P01AtanDown ^ 2)) * q11EdgeS000G025082P01AtanH4)) = q11EdgeS000G025082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P01AtanDown ^ 2) 3 2 q11EdgeS000G025082P01AtanH4 q11EdgeS000G025082P01AtanH3 q11EdgeS000G025082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_79082f96146fa859 : q11EdgeS000G025082P01AtanH2 = N3.frac (298828083967521473080873069397506947312900021874580358162021131329728133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G025082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P01AtanH2_exact : hsum (-q11EdgeS000G025082P01AtanDown ^ 2) 2 4 = q11EdgeS000G025082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G025082P01AtanDown = N3.frac (6061893665) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6061893665 : Int) * (6061893665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36746554805767132225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P01AtanDown ^ 2) = (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) := pow_two q11EdgeS000G025082P01AtanDown
  have hBridge8 : (q11EdgeS000G025082P01AtanDown ^ 2) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P01AtanDown ^ 2)) = N3.frac (-36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P01AtanH2 = N3.frac (298828083967521473080873069397506947312900021874580358162021131329728133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_79082f96146fa859
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P01AtanH3 = N3.frac (564976381560153742154334399017208449749116217279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_83643eebd51e9b6a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-36746554805767132225 : Int) * (564976381560153742154334399017208449749116217279 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-20760935568964192478958777473343519277727096509901901691139822715775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P01AtanDown ^ 2)) * q11EdgeS000G025082P01AtanH3) = N3.frac (-20760935568964192478958777473343519277727096509901901691139822715775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-20760935568964192478958777473343519277727096509901901691139822715775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298828083967521473080873069397506947312900021874580358162021131329728133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082P01AtanDown ^ 2)) * q11EdgeS000G025082P01AtanH3)) = N3.frac (298828083967521473080873069397506947312900021874580358162021131329728133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298828083967521473080873069397506947312900021874580358162021131329728133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298828083967521473080873069397506947312900021874580358162021131329728133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082P01AtanDown ^ 2)) * q11EdgeS000G025082P01AtanH3)) = q11EdgeS000G025082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P01AtanDown ^ 2) 2 3 q11EdgeS000G025082P01AtanH3 q11EdgeS000G025082P01AtanH2 q11EdgeS000G025082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b9aaa60012f35d95 : q11EdgeS000G025082P01AtanH1 = N3.frac (7526688788019257592787469839157612910219732939579051368604663013999178466816090701930574024511) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G025082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P01AtanH1_exact : hsum (-q11EdgeS000G025082P01AtanDown ^ 2) 1 5 = q11EdgeS000G025082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G025082P01AtanDown = N3.frac (6061893665) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6061893665 : Int) * (6061893665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36746554805767132225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P01AtanDown ^ 2) = (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) := pow_two q11EdgeS000G025082P01AtanDown
  have hBridge8 : (q11EdgeS000G025082P01AtanDown ^ 2) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P01AtanDown ^ 2)) = N3.frac (-36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P01AtanH1 = N3.frac (7526688788019257592787469839157612910219732939579051368604663013999178466816090701930574024511) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b9aaa60012f35d95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P01AtanH2 = N3.frac (298828083967521473080873069397506947312900021874580358162021131329728133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_79082f96146fa859
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-36746554805767132225 : Int) * (298828083967521473080873069397506947312900021874580358162021131329728133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-2196180513002982060705425203448773026494243410249013746512086814614817109201764123262677185 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P01AtanDown ^ 2)) * q11EdgeS000G025082P01AtanH2) = N3.frac (-2196180513002982060705425203448773026494243410249013746512086814614817109201764123262677185) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-2196180513002982060705425203448773026494243410249013746512086814614817109201764123262677185 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7526688788019257592787469839157612910219732939579051368604663013999178466816090701930574024511 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082P01AtanDown ^ 2)) * q11EdgeS000G025082P01AtanH2)) = N3.frac (7526688788019257592787469839157612910219732939579051368604663013999178466816090701930574024511) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7526688788019257592787469839157612910219732939579051368604663013999178466816090701930574024511 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7526688788019257592787469839157612910219732939579051368604663013999178466816090701930574024511 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082P01AtanDown ^ 2)) * q11EdgeS000G025082P01AtanH2)) = q11EdgeS000G025082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P01AtanDown ^ 2) 1 4 q11EdgeS000G025082P01AtanH2 q11EdgeS000G025082P01AtanH1 q11EdgeS000G025082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6dccc4cb3c2938ab : q11EdgeS000G025082P01AtanH0 = N3.frac (1706322813499280978239790311437888379978988008819260447851795271497330559943933796860120643690680132004564769502196993) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G025082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P01AtanH0_exact : hsum (-q11EdgeS000G025082P01AtanDown ^ 2) 0 6 = q11EdgeS000G025082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G025082P01AtanDown = N3.frac (6061893665) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6061893665 : Int) * (6061893665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36746554805767132225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P01AtanDown ^ 2) = (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) := pow_two q11EdgeS000G025082P01AtanDown
  have hBridge8 : (q11EdgeS000G025082P01AtanDown ^ 2) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P01AtanDown ^ 2)) = N3.frac (-36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P01AtanH0 = N3.frac (1706322813499280978239790311437888379978988008819260447851795271497330559943933796860120643690680132004564769502196993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6dccc4cb3c2938ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P01AtanH1 = N3.frac (7526688788019257592787469839157612910219732939579051368604663013999178466816090701930574024511) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b9aaa60012f35d95
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-36746554805767132225 : Int) * (7526688788019257592787469839157612910219732939579051368604663013999178466816090701930574024511 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-276579882054902642045612899581892953528198332774210953715186574062264284039137746759763474022776687872305327966975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P01AtanDown ^ 2)) * q11EdgeS000G025082P01AtanH1) = N3.frac (-276579882054902642045612899581892953528198332774210953715186574062264284039137746759763474022776687872305327966975) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-276579882054902642045612899581892953528198332774210953715186574062264284039137746759763474022776687872305327966975 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1706322813499280978239790311437888379978988008819260447851795271497330559943933796860120643690680132004564769502196993 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082P01AtanDown ^ 2)) * q11EdgeS000G025082P01AtanH1)) = N3.frac (1706322813499280978239790311437888379978988008819260447851795271497330559943933796860120643690680132004564769502196993) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1706322813499280978239790311437888379978988008819260447851795271497330559943933796860120643690680132004564769502196993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1706322813499280978239790311437888379978988008819260447851795271497330559943933796860120643690680132004564769502196993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082P01AtanDown ^ 2)) * q11EdgeS000G025082P01AtanH1)) = q11EdgeS000G025082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P01AtanDown ^ 2) 0 5 q11EdgeS000G025082P01AtanH1 q11EdgeS000G025082P01AtanH0 q11EdgeS000G025082P01AtanH1_exact hBridge33
theorem q11EdgeS000G025082P01AtanP0_exact : (q11EdgeS000G025082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G025082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G025082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cb460f4e8c7c0257 : q11EdgeS000G025082P01AtanP1 = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G025082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P01AtanP1_exact : (q11EdgeS000G025082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G025082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G025082P01AtanP1 = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cb460f4e8c7c0257
  have hBridge2 : q11EdgeS000G025082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082P01AtanDown = N3.frac (6061893665) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6061893665 : Int) * (6061893665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36746554805767132225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P01AtanDown ^ 2) = (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) := pow_two q11EdgeS000G025082P01AtanDown
  have hBridge10 : (q11EdgeS000G025082P01AtanDown ^ 2) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (36746554805767132225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36746554805767132225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P01AtanP0 * (q11EdgeS000G025082P01AtanDown ^ 2)) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36746554805767132225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (36746554805767132225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P01AtanP0 * (q11EdgeS000G025082P01AtanDown ^ 2)) = q11EdgeS000G025082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P01AtanDown ^ 2) 0 q11EdgeS000G025082P01AtanP0 q11EdgeS000G025082P01AtanP1 q11EdgeS000G025082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_76eb78d604fba0b9 : q11EdgeS000G025082P01AtanP2 = N3.frac (1350309290093247520722876674100633450625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G025082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P01AtanP2_exact : (q11EdgeS000G025082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G025082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G025082P01AtanP2 = N3.frac (1350309290093247520722876674100633450625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_76eb78d604fba0b9
  have hBridge2 : q11EdgeS000G025082P01AtanP1 = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cb460f4e8c7c0257
  have hBridge3 : q11EdgeS000G025082P01AtanDown = N3.frac (6061893665) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6061893665 : Int) * (6061893665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36746554805767132225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P01AtanDown ^ 2) = (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) := pow_two q11EdgeS000G025082P01AtanDown
  have hBridge10 : (q11EdgeS000G025082P01AtanDown ^ 2) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36746554805767132225 : Int) * (36746554805767132225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1350309290093247520722876674100633450625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P01AtanP1 * (q11EdgeS000G025082P01AtanDown ^ 2)) = N3.frac (1350309290093247520722876674100633450625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1350309290093247520722876674100633450625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1350309290093247520722876674100633450625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P01AtanP1 * (q11EdgeS000G025082P01AtanDown ^ 2)) = q11EdgeS000G025082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P01AtanDown ^ 2) 1 q11EdgeS000G025082P01AtanP1 q11EdgeS000G025082P01AtanP2 q11EdgeS000G025082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_69f7967bd20960fa : q11EdgeS000G025082P01AtanP3 = N3.frac (49619214333148029350820964350142925170011242816012383890625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G025082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P01AtanP3_exact : (q11EdgeS000G025082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G025082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G025082P01AtanP3 = N3.frac (49619214333148029350820964350142925170011242816012383890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_69f7967bd20960fa
  have hBridge2 : q11EdgeS000G025082P01AtanP2 = N3.frac (1350309290093247520722876674100633450625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_76eb78d604fba0b9
  have hBridge3 : q11EdgeS000G025082P01AtanDown = N3.frac (6061893665) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6061893665 : Int) * (6061893665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36746554805767132225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P01AtanDown ^ 2) = (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) := pow_two q11EdgeS000G025082P01AtanDown
  have hBridge10 : (q11EdgeS000G025082P01AtanDown ^ 2) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1350309290093247520722876674100633450625 : Int) * (36746554805767132225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (49619214333148029350820964350142925170011242816012383890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P01AtanP2 * (q11EdgeS000G025082P01AtanDown ^ 2)) = N3.frac (49619214333148029350820964350142925170011242816012383890625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49619214333148029350820964350142925170011242816012383890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (49619214333148029350820964350142925170011242816012383890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P01AtanP2 * (q11EdgeS000G025082P01AtanDown ^ 2)) = q11EdgeS000G025082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P01AtanDown ^ 2) 2 q11EdgeS000G025082P01AtanP2 q11EdgeS000G025082P01AtanP3 q11EdgeS000G025082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_656abfb1000fac05 : q11EdgeS000G025082P01AtanP4 = N3.frac (1823335178912130087011830877245738801301402897858440824172013533884694312890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G025082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P01AtanP4_exact : (q11EdgeS000G025082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G025082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G025082P01AtanP4 = N3.frac (1823335178912130087011830877245738801301402897858440824172013533884694312890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_656abfb1000fac05
  have hBridge2 : q11EdgeS000G025082P01AtanP3 = N3.frac (49619214333148029350820964350142925170011242816012383890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_69f7967bd20960fa
  have hBridge3 : q11EdgeS000G025082P01AtanDown = N3.frac (6061893665) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6061893665 : Int) * (6061893665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36746554805767132225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P01AtanDown ^ 2) = (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) := pow_two q11EdgeS000G025082P01AtanDown
  have hBridge10 : (q11EdgeS000G025082P01AtanDown ^ 2) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49619214333148029350820964350142925170011242816012383890625 : Int) * (36746554805767132225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1823335178912130087011830877245738801301402897858440824172013533884694312890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P01AtanP3 * (q11EdgeS000G025082P01AtanDown ^ 2)) = N3.frac (1823335178912130087011830877245738801301402897858440824172013533884694312890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1823335178912130087011830877245738801301402897858440824172013533884694312890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1823335178912130087011830877245738801301402897858440824172013533884694312890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P01AtanP3 * (q11EdgeS000G025082P01AtanDown ^ 2)) = q11EdgeS000G025082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P01AtanDown ^ 2) 3 q11EdgeS000G025082P01AtanP3 q11EdgeS000G025082P01AtanP4 q11EdgeS000G025082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bb2a68b627f7397c : q11EdgeS000G025082P01AtanP5 = N3.frac (67001286081177807694389297447240597736922232387952190977941857514573554644286247974895756337890625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G025082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P01AtanP5_exact : (q11EdgeS000G025082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G025082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G025082P01AtanP5 = N3.frac (67001286081177807694389297447240597736922232387952190977941857514573554644286247974895756337890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bb2a68b627f7397c
  have hBridge2 : q11EdgeS000G025082P01AtanP4 = N3.frac (1823335178912130087011830877245738801301402897858440824172013533884694312890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_656abfb1000fac05
  have hBridge3 : q11EdgeS000G025082P01AtanDown = N3.frac (6061893665) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6061893665 : Int) * (6061893665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36746554805767132225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P01AtanDown ^ 2) = (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) := pow_two q11EdgeS000G025082P01AtanDown
  have hBridge10 : (q11EdgeS000G025082P01AtanDown ^ 2) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1823335178912130087011830877245738801301402897858440824172013533884694312890625 : Int) * (36746554805767132225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (67001286081177807694389297447240597736922232387952190977941857514573554644286247974895756337890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P01AtanP4 * (q11EdgeS000G025082P01AtanDown ^ 2)) = N3.frac (67001286081177807694389297447240597736922232387952190977941857514573554644286247974895756337890625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67001286081177807694389297447240597736922232387952190977941857514573554644286247974895756337890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (67001286081177807694389297447240597736922232387952190977941857514573554644286247974895756337890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P01AtanP4 * (q11EdgeS000G025082P01AtanDown ^ 2)) = q11EdgeS000G025082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P01AtanDown ^ 2) 4 q11EdgeS000G025082P01AtanP4 q11EdgeS000G025082P01AtanP5 q11EdgeS000G025082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ae831e6096246325 : q11EdgeS000G025082P01AtanP6 = N3.frac (2462066431038882835060942471887692202527660284319086324274503840721311675015714672217757567378107475360747011962890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G025082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P01AtanP6_exact : (q11EdgeS000G025082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G025082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G025082P01AtanP6 = N3.frac (2462066431038882835060942471887692202527660284319086324274503840721311675015714672217757567378107475360747011962890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ae831e6096246325
  have hBridge2 : q11EdgeS000G025082P01AtanP5 = N3.frac (67001286081177807694389297447240597736922232387952190977941857514573554644286247974895756337890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bb2a68b627f7397c
  have hBridge3 : q11EdgeS000G025082P01AtanDown = N3.frac (6061893665) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6061893665 : Int) * (6061893665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (36746554805767132225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P01AtanDown ^ 2) = (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanDown) := pow_two q11EdgeS000G025082P01AtanDown
  have hBridge10 : (q11EdgeS000G025082P01AtanDown ^ 2) = N3.frac (36746554805767132225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67001286081177807694389297447240597736922232387952190977941857514573554644286247974895756337890625 : Int) * (36746554805767132225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2462066431038882835060942471887692202527660284319086324274503840721311675015714672217757567378107475360747011962890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P01AtanP5 * (q11EdgeS000G025082P01AtanDown ^ 2)) = N3.frac (2462066431038882835060942471887692202527660284319086324274503840721311675015714672217757567378107475360747011962890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2462066431038882835060942471887692202527660284319086324274503840721311675015714672217757567378107475360747011962890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2462066431038882835060942471887692202527660284319086324274503840721311675015714672217757567378107475360747011962890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P01AtanP5 * (q11EdgeS000G025082P01AtanDown ^ 2)) = q11EdgeS000G025082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P01AtanDown ^ 2) 5 q11EdgeS000G025082P01AtanP5 q11EdgeS000G025082P01AtanP6 q11EdgeS000G025082P01AtanP5_exact hBridge19
def q11EdgeS000G025082P01AtanSeries : QI := ⟨((10159972536237613889826763628366624816198932086036870029644521514289383233576359016620807907178706723463934746514964410335324317359218582903881380353835 : Rat) / (9009 * 2 ^ 494)), ((10159972536656691654146913218764949275887741157980497053372378248932837078622738237070656578165178517892366313363825114258284585046883168262660195657941 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS000G025082P01AtanShifted : QI := ⟨((10159972536237613889826763628366624816198932086036870029644521514289383233576359016620807907178706723463934746514964410335324317359218582903881380353835 : Rat) / (9009 * 2 ^ 494)), ((10159972536656691654146913218764949275887741157980497053372378248932837078622738237070656578165178517892366313363825114258284585046883168262660195657941 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS000G025082P01AtanPositive : QI := ⟨((68057339958213218441725574150278926134410575320948811328947145410498280428852957573599651268716459390265110444933803948026788558775877457924779193751695251892462133563 : Rat) / (859165191650390625 * 2 ^ 494)), ((68057339958253184811986199413907549733157274282352764364614954467705970458481894713385955298244038280839292302023721962150721796296537138383044789635678910936500166341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G025082P01AtanValue : QI := ⟨((851432590599 : Rat) / 549755813888), ((106429073825 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_ce487129004088e6 : q11EdgeS000G025082P01AtanSeries.lo = N3.frac (10159972536237613889826763628366624816198932086036870029644521514289383233576359016620807907178706723463934746514964410335324317359218582903881380353835) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G025082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d62e3b9f5da5e0b3 : q11EdgeS000G025082P01AtanSeries.hi = N3.frac (10159972536656691654146913218764949275887741157980497053372378248932837078622738237070656578165178517892366313363825114258284585046883168262660195657941) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G025082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P01AtanSeries_exact : atser q11EdgeS000G025082P01AtanRatio = q11EdgeS000G025082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G025082P01AtanRatio q11EdgeS000G025082P01AtanDown q11EdgeS000G025082P01AtanUp q11EdgeS000G025082P01AtanH0 q11EdgeS000G025082P01AtanP6 q11EdgeS000G025082P01AtanSeries
    q11EdgeS000G025082P01AtanDown_exact q11EdgeS000G025082P01AtanUp_exact q11EdgeS000G025082P01AtanH0_exact q11EdgeS000G025082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P01AtanDown = N3.frac (6061893665) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G025082P01AtanUp = N3.frac (24247574661) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G025082P01AtanH0 = N3.frac (1706322813499280978239790311437888379978988008819260447851795271497330559943933796860120643690680132004564769502196993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6dccc4cb3c2938ab
  have hBridge7 : q11EdgeS000G025082P01AtanP6 = N3.frac (2462066431038882835060942471887692202527660284319086324274503840721311675015714672217757567378107475360747011962890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ae831e6096246325
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (6061893665 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6061893665 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G025082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (6061893665 : Int) * (1706322813499280978239790311437888379978988008819260447851795271497330559943933796860120643690680132004564769502196993 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (10343547453596267844046787739833712611571740243772439038817860615166623185735035038365762221124256111739834927327553155448749345 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanH0) = N3.frac (10343547453596267844046787739833712611571740243772439038817860615166623185735035038365762221124256111739834927327553155448749345) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6061893665 : Int) * (2462066431038882835060942471887692202527660284319086324274503840721311675015714672217757567378107475360747011962890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (14924784901123763226533167059265441953972320864785968227707750553086688273268299546964376098195160364578455901485525894775390625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanP6) = N3.frac (14924784901123763226533167059265441953972320864785968227707750553086688273268299546964376098195160364578455901485525894775390625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14924784901123763226533167059265441953972320864785968227707750553086688273268299546964376098195160364578455901485525894775390625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (14924784901123763226533167059265441953972320864785968227707750553086688273268299546964376098195160364578455901485525894775390625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanP6) / (13 : Rat)) = N3.frac (14924784901123763226533167059265441953972320864785968227707750553086688273268299546964376098195160364578455901485525894775390625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((10343547453596267844046787739833712611571740243772439038817860615166623185735035038365762221124256111739834927327553155448749345 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (14924784901123763226533167059265441953972320864785968227707750553086688273268299546964376098195160364578455901485525894775390625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (10159972536237613889826763628366624816198932086036870029644521514289383233576359016620807907178706723463934746514964410335324317359218582903881380353835 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanH0) - ((q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanP6) / (13 : Rat))) = N3.frac (10159972536237613889826763628366624816198932086036870029644521514289383233576359016620807907178706723463934746514964410335324317359218582903881380353835) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((10343547453596267844046787739833712611571740243772439038817860615166623185735035038365762221124256111739834927327553155448749345 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (14924784901123763226533167059265441953972320864785968227707750553086688273268299546964376098195160364578455901485525894775390625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (10159972536237613889847449380239582352030907055581011932192727151007976585539961958887386057125456586636027371787062902600630057238677521794040071760085 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanH0) + ((q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanP6) / (13 : Rat))) = N3.frac (10159972536237613889847449380239582352030907055581011932192727151007976585539961958887386057125456586636027371787062902600630057238677521794040071760085) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24247574661 : Int) * 274877906944 - (6061893665 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G025082P01AtanUp - q11EdgeS000G025082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((10159972536237613889847449380239582352030907055581011932192727151007976585539961958887386057125456586636027371787062902600630057238677521794040071760085 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (10159972536656691654146913218764949275887741157980497053372378248932837078622738237070656578165178517892366313363825114258284585046883168262660195657941 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanH0) + ((q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G025082P01AtanUp - q11EdgeS000G025082P01AtanDown)) = N3.frac (10159972536656691654146913218764949275887741157980497053372378248932837078622738237070656578165178517892366313363825114258284585046883168262660195657941) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G025082P01AtanSeries.lo = N3.frac (10159972536237613889826763628366624816198932086036870029644521514289383233576359016620807907178706723463934746514964410335324317359218582903881380353835) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ce487129004088e6
  have hBridge52 : q11EdgeS000G025082P01AtanSeries.hi = N3.frac (10159972536656691654146913218764949275887741157980497053372378248932837078622738237070656578165178517892366313363825114258284585046883168262660195657941) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d62e3b9f5da5e0b3
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (10159972536237613889826763628366624816198932086036870029644521514289383233576359016620807907178706723463934746514964410335324317359218582903881380353835 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (10159972536237613889826763628366624816198932086036870029644521514289383233576359016620807907178706723463934746514964410335324317359218582903881380353835 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanH0) - ((q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanP6) / (13 : Rat))) = q11EdgeS000G025082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (10159972536656691654146913218764949275887741157980497053372378248932837078622738237070656578165178517892366313363825114258284585046883168262660195657941 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (10159972536656691654146913218764949275887741157980497053372378248932837078622738237070656578165178517892366313363825114258284585046883168262660195657941 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanH0) + ((q11EdgeS000G025082P01AtanDown * q11EdgeS000G025082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G025082P01AtanUp - q11EdgeS000G025082P01AtanDown)) = q11EdgeS000G025082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fcb9f7289d67cd7b : q11EdgeS000G025082P01AtanShifted.lo = N3.frac (10159972536237613889826763628366624816198932086036870029644521514289383233576359016620807907178706723463934746514964410335324317359218582903881380353835) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G025082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e933105d29ccb53d : q11EdgeS000G025082P01AtanShifted.hi = N3.frac (10159972536656691654146913218764949275887741157980497053372378248932837078622738237070656578165178517892366313363825114258284585046883168262660195657941) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G025082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P01AtanShifted_exact : atanS q11EdgeS000G025082P01AtanReduced = q11EdgeS000G025082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G025082P01AtanReduced q11EdgeS000G025082P01AtanRatio q11EdgeS000G025082P01AtanIndex q11EdgeS000G025082P01AtanSeries q11EdgeS000G025082P01AtanShifted
    q11EdgeS000G025082P01AtanIndex_exact q11EdgeS000G025082P01AtanRatio_exact q11EdgeS000G025082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P01AtanSeries.lo = N3.frac (10159972536237613889826763628366624816198932086036870029644521514289383233576359016620807907178706723463934746514964410335324317359218582903881380353835) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ce487129004088e6
  have hBridge5 : q11EdgeS000G025082P01AtanSeries.hi = N3.frac (10159972536656691654146913218764949275887741157980497053372378248932837078622738237070656578165178517892366313363825114258284585046883168262660195657941) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d62e3b9f5da5e0b3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (10159972536237613889826763628366624816198932086036870029644521514289383233576359016620807907178706723463934746514964410335324317359218582903881380353835 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (10159972536237613889826763628366624816198932086036870029644521514289383233576359016620807907178706723463934746514964410335324317359218582903881380353835 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G025082P01AtanSeries.lo) = N3.frac (10159972536237613889826763628366624816198932086036870029644521514289383233576359016620807907178706723463934746514964410335324317359218582903881380353835) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (10159972536656691654146913218764949275887741157980497053372378248932837078622738237070656578165178517892366313363825114258284585046883168262660195657941 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (10159972536656691654146913218764949275887741157980497053372378248932837078622738237070656578165178517892366313363825114258284585046883168262660195657941 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G025082P01AtanSeries.hi) = N3.frac (10159972536656691654146913218764949275887741157980497053372378248932837078622738237070656578165178517892366313363825114258284585046883168262660195657941) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G025082P01AtanShifted.lo = N3.frac (10159972536237613889826763628366624816198932086036870029644521514289383233576359016620807907178706723463934746514964410335324317359218582903881380353835) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fcb9f7289d67cd7b
  have hBridge17 : q11EdgeS000G025082P01AtanShifted.hi = N3.frac (10159972536656691654146913218764949275887741157980497053372378248932837078622738237070656578165178517892366313363825114258284585046883168262660195657941) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e933105d29ccb53d
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (10159972536237613889826763628366624816198932086036870029644521514289383233576359016620807907178706723463934746514964410335324317359218582903881380353835 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (10159972536237613889826763628366624816198932086036870029644521514289383233576359016620807907178706723463934746514964410335324317359218582903881380353835 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G025082P01AtanSeries.lo) = q11EdgeS000G025082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (10159972536656691654146913218764949275887741157980497053372378248932837078622738237070656578165178517892366313363825114258284585046883168262660195657941 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (10159972536656691654146913218764949275887741157980497053372378248932837078622738237070656578165178517892366313363825114258284585046883168262660195657941 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G025082P01AtanSeries.hi) = q11EdgeS000G025082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G025082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_86a5d92b55076fc3 : q11EdgeS000G025082P01AtanPositive.lo = N3.frac (68057339958213218441725574150278926134410575320948811328947145410498280428852957573599651268716459390265110444933803948026788558775877457924779193751695251892462133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G025082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_778a91ad2556defb : q11EdgeS000G025082P01AtanPositive.hi = N3.frac (68057339958253184811986199413907549733157274282352764364614954467705970458481894713385955298244038280839292302023721962150721796296537138383044789635678910936500166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G025082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P01AtanPositive_exact : atanP q11EdgeS000G025082P01AtanMagnitude = q11EdgeS000G025082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G025082P01AtanMagnitude q11EdgeS000G025082P01AtanReduced q11EdgeS000G025082P01AtanShifted q11EdgeS000G025082P01AtanPositive
    q11EdgeS000G025082P01AtanReduced_exact q11EdgeS000G025082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P01AtanMagnitude = N3.frac (5077997616130407965687) (111985288025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (111985288025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111985288024999999999 rfl
  have hInt7 : (1 : Int) * 111985288025000000000 < (5077997616130407965687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4966012328105407965686 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G025082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G025082P01AtanShifted.lo = N3.frac (10159972536237613889826763628366624816198932086036870029644521514289383233576359016620807907178706723463934746514964410335324317359218582903881380353835) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fcb9f7289d67cd7b
  have hBridge24 : q11EdgeS000G025082P01AtanShifted.hi = N3.frac (10159972536656691654146913218764949275887741157980497053372378248932837078622738237070656578165178517892366313363825114258284585046883168262660195657941) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e933105d29ccb53d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (10159972536656691654146913218764949275887741157980497053372378248932837078622738237070656578165178517892366313363825114258284585046883168262660195657941 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68057339958213218441725574150278926134410575320948811328947145410498280428852957573599651268716459390265110444933803948026788558775877457924779193751695251892462133563 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082P01AtanShifted.hi) = N3.frac (68057339958213218441725574150278926134410575320948811328947145410498280428852957573599651268716459390265110444933803948026788558775877457924779193751695251892462133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (10159972536237613889826763628366624816198932086036870029644521514289383233576359016620807907178706723463934746514964410335324317359218582903881380353835 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68057339958253184811986199413907549733157274282352764364614954467705970458481894713385955298244038280839292302023721962150721796296537138383044789635678910936500166341 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082P01AtanShifted.lo) = N3.frac (68057339958253184811986199413907549733157274282352764364614954467705970458481894713385955298244038280839292302023721962150721796296537138383044789635678910936500166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G025082P01AtanPositive.lo = N3.frac (68057339958213218441725574150278926134410575320948811328947145410498280428852957573599651268716459390265110444933803948026788558775877457924779193751695251892462133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86a5d92b55076fc3
  have hBridge46 : q11EdgeS000G025082P01AtanPositive.hi = N3.frac (68057339958253184811986199413907549733157274282352764364614954467705970458481894713385955298244038280839292302023721962150721796296537138383044789635678910936500166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_778a91ad2556defb
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68057339958213218441725574150278926134410575320948811328947145410498280428852957573599651268716459390265110444933803948026788558775877457924779193751695251892462133563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68057339958213218441725574150278926134410575320948811328947145410498280428852957573599651268716459390265110444933803948026788558775877457924779193751695251892462133563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082P01AtanShifted.hi) = q11EdgeS000G025082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68057339958253184811986199413907549733157274282352764364614954467705970458481894713385955298244038280839292302023721962150721796296537138383044789635678910936500166341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68057339958253184811986199413907549733157274282352764364614954467705970458481894713385955298244038280839292302023721962150721796296537138383044789635678910936500166341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082P01AtanShifted.lo) = q11EdgeS000G025082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G025082P01AtanValue_exact : atanI q11EdgeS000G025082P01AtanArgument = q11EdgeS000G025082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G025082P01AtanArgument q11EdgeS000G025082P01AtanMagnitude q11EdgeS000G025082P01AtanPositive q11EdgeS000G025082P01AtanValue
    q11EdgeS000G025082P01AtanMagnitude_exact q11EdgeS000G025082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P01AtanArgument = N3.frac (5077997616130407965687) (111985288025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (111985288025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111985288024999999999 rfl
  have hInt7 : (0 : Int) * 111985288025000000000 ≤ (5077997616130407965687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5077997616130407965687 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G025082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082P01AtanPositive.lo = N3.frac (68057339958213218441725574150278926134410575320948811328947145410498280428852957573599651268716459390265110444933803948026788558775877457924779193751695251892462133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86a5d92b55076fc3
  have hBridge10 : q11EdgeS000G025082P01AtanPositive.hi = N3.frac (68057339958253184811986199413907549733157274282352764364614954467705970458481894713385955298244038280839292302023721962150721796296537138383044789635678910936500166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_778a91ad2556defb
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1702865181198 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68057339958213218441725574150278926134410575320948811328947145410498280428852957573599651268716459390265110444933803948026788558775877457924779193751695251892462133563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39280965872338493938081958202663692444699564691540055667559254269433305564742571848755019183508959369413645697667871071137558519618228187277610658971384978296052645888 rfl
  have hInt13 : (68057339958213218441725574150278926134410575320948811328947145410498280428852957573599651268716459390265110444933803948026788558775877457924779193751695251892462133563 : Int) * 1099511627776 < ((1702865181198 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4662522705468965456475556552346675131064686351067327298206597370043216302487535138219727195395726830865855587445804343964145875529753316354214646628615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G025082P01AtanPositive.lo) = N3.frac (1702865181198) 1099511627776 := root129_rdn_cert (1702865181198 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1702865181200 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68057339958253184811986199413907549733157274282352764364614954467705970458481894713385955298244038280839292302023721962150721796296537138383044789635678910936500166341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39280966116089435515381504852043373428844314177101996395776572412115127536733261158476507064079150137516506520345388241926017814469869647783263956266226466087675887615 rfl
  have hInt17 : (68057339958253184811986199413907549733157274282352764364614954467705970458481894713385955298244038280839292302023721962150721796296537138383044789635678910936500166341 : Int) * 1099511627776 ≤ (1702865181200 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4662522461718023879176009902966994146919936865505386569989279227361394330496845828498239314825536062762994764768287173175686580678111855848561349333773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G025082P01AtanPositive.hi) = N3.frac (1702865181200) 1099511627776 := root129_rup_cert (1702865181200 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G025082P01AtanValue.lo = N3.frac (851432590599) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G025082P01AtanValue.hi = N3.frac (106429073825) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702865181198 : Int) * 549755813888 = (851432590599 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G025082P01AtanPositive.lo) = q11EdgeS000G025082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702865181200 : Int) * 68719476736 = (106429073825 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G025082P01AtanPositive.hi) = q11EdgeS000G025082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G025082P01 : EV := ⟨⟨((-574546025541 : Rat) / 1099511627776), ((-287273012769 : Rat) / 549755813888)⟩, ⟨((1557979040551 : Rat) / 2199023255552), ((1557979040553 : Rat) / 2199023255552)⟩, ⟨((851432590599 : Rat) / 549755813888), ((106429073825 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G025082P01AtU_exact : edge q11EdgeS000G025082P01U q11EdgeS000G025082Y = q11EdgeS000G025082P01 := by
  refine q11Edge082_exact q11EdgeS000G025082P01U q11EdgeS000G025082Y q11EdgeS000G025082P01LogArgument q11EdgeS000G025082P01AtanArgument q11EdgeS000G025082P01LogValue q11EdgeS000G025082P01AtanValue q11EdgeS000G025082P01
    q11EdgeS000G025082P01LogArgument_exact q11EdgeS000G025082P01AtanArgument_exact q11EdgeS000G025082P01LogValue_exact q11EdgeS000G025082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P01U = N3.frac (5077997616130407965687) (2500956557253602502500) := rfl
  have hBridge5 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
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
  have hInt17 : 0 < (2500956557253602502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500956557253602502499 rfl
  have hInt18 : (0 : Int) * 2500956557253602502500 ≤ (5077997616130407965687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5077997616130407965687 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G025082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000382622901441001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000382622901441000 rfl
  have hInt22 : (0 : Int) * 1000382622901441001 ≤ (44794115210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44794115210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G025082P01LogValue.lo = N3.frac (1557979040551) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G025082P01LogValue.hi = N3.frac (1557979040553) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1557979040551 : Int) * (2199023255552 : Int) = (1557979040551 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P01LogValue.lo) = N3.frac (1557979040551) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1557979040553 : Int) * (2199023255552 : Int) = (1557979040553 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P01LogValue.hi) = N3.frac (1557979040553) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G025082P01AtanValue.lo = N3.frac (851432590599) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G025082P01AtanValue.hi = N3.frac (106429073825) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1557979040551 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-641044215001 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P01LogValue.lo) - (1 : Rat)) = N3.frac (-641044215001) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500956557253602502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5077997616130407965687 : Int) * (-641044215001 : Int) * (5499661630525938855127684218880000 : Int) = (-3255220995609266709609700258670687 : Int) * 2500956557253602502500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3255220995609266709609700258670687) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296610648848389730568503296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44794115210000000 : Int) * (851432590599 : Int) * (4296610648848389730568503296 : Int) = (297962262162815382115546875 : Int) * 1000382622901441001 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G025082Y * q11EdgeS000G025082P01AtanValue.lo) = N3.frac (297962262162815382115546875) (4296610648848389730568503296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296610648848389730568503296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3255220995609266709609700258670687 : Int) * 4296610648848389730568503296 + (297962262162815382115546875 : Int) * 5499661630525938855127684218880000) * (5499661630525938855127684218880000 : Int) = (-2873829300040863020501800258670687 : Int) * 5499661630525938855127684218880000 * 4296610648848389730568503296 := rfl
  have hBridge57 : ((q11EdgeS000G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P01AtanValue.lo)) = N3.frac (-2873829300040863020501800258670687) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1557979040553 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-641044214999 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P01LogValue.hi) - (1 : Rat)) = N3.frac (-641044214999) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500956557253602502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5077997616130407965687 : Int) * (-641044214999 : Int) * (5499661630525938855127684218880000 : Int) = (-3255220995599110714377439442739313 : Int) * 2500956557253602502500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3255220995599110714377439442739313) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537076331106048716321062912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44794115210000000 : Int) * (106429073825 : Int) * (537076331106048716321062912 : Int) = (37245282770395667017578125 : Int) * 1000382622901441001 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G025082Y * q11EdgeS000G025082P01AtanValue.hi) = N3.frac (37245282770395667017578125) (537076331106048716321062912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537076331106048716321062912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3255220995599110714377439442739313 : Int) * 537076331106048716321062912 + (37245282770395667017578125 : Int) * 5499661630525938855127684218880000) * (5499661630525938855127684218880000 : Int) = (-2873829300030259084117439442739313 : Int) * 5499661630525938855127684218880000 * 537076331106048716321062912 := rfl
  have hBridge77 : ((q11EdgeS000G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P01AtanValue.hi)) = N3.frac (-2873829300030259084117439442739313) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5499661630525938855127684218880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-574546025541 : Int) * 5499661630525938855127684218880000 ≤ (-2873829300040863020501800258670687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 721767733416293287386193107877888 rfl
  have hInt80 : (-2873829300040863020501800258670687 : Int) * 1099511627776 < ((-574546025541 : Int)+1) * 5499661630525938855127684218880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4777893897109645567741491111002111 rfl
  have hBridge81 : (rdn ((q11EdgeS000G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P01AtanValue.lo))) = N3.frac (-574546025541) 1099511627776 := root129_rdn_cert (-574546025541 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5499661630525938855127684218880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-574546025538 : Int)-1) * 5499661630525938855127684218880000 < (-2873829300030259084117439442739313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1381595827166128291147364918362111 rfl
  have hInt84 : (-2873829300030259084117439442739313 : Int) * 1099511627776 ≤ (-574546025538 : Int) * 5499661630525938855127684218880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4118065803359810563980319300517888 rfl
  have hBridge85 : (rup ((q11EdgeS000G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P01AtanValue.hi))) = N3.frac (-574546025538) 1099511627776 := root129_rup_cert (-574546025538 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G025082P01.g.lo = N3.frac (-574546025541) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-574546025541 : Int) * 1099511627776 = (-574546025541 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P01AtanValue.lo))) = q11EdgeS000G025082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G025082P01.g.hi = N3.frac (-287273012769) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-574546025538 : Int) * 549755813888 = (-287273012769 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P01AtanValue.hi))) = q11EdgeS000G025082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G025082P01.l.lo = N3.frac (1557979040551) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1557979040551 : Int) * 2199023255552 = (1557979040551 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P01LogValue.lo) = q11EdgeS000G025082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G025082P01.l.hi = N3.frac (1557979040553) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1557979040553 : Int) * 2199023255552 = (1557979040553 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P01LogValue.hi) = q11EdgeS000G025082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G025082P01.a.lo = N3.frac (851432590599) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (851432590599 : Int) * 549755813888 = (851432590599 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G025082P01AtanValue.lo = q11EdgeS000G025082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G025082P01.a.hi = N3.frac (106429073825) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (106429073825 : Int) * 68719476736 = (106429073825 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G025082P01AtanValue.hi = q11EdgeS000G025082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G025082P01_exact : edge (q11EdgeS000G025082X - pinnedEdge 1) q11EdgeS000G025082Y = q11EdgeS000G025082P01 := by
  rw [q11EdgeS000G025082P01U_exact]
  exact q11EdgeS000G025082P01AtU_exact

end Li2Lean.P0.Q11Data
end
