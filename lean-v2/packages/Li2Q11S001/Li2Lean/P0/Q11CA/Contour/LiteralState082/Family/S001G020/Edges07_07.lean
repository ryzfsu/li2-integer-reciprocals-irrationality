/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G020.Coordinates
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
def q11EdgeS001G020082P07U : Rat := ((799156408502634032827 : Rat) / 626347703495425005625)
def q11EdgeS001G020082P07LogArgument : Rat := ((643068147688552800676588844287933713611929 : Rat) / 392311445673992837809407594948531281640625)
def q11EdgeS001G020082P07AtanArgument : Rat := ((799156408502634032827 : Rat) / 66461887106250000000)
theorem q11EdgeS001G020082P07U_exact : q11EdgeS001G020082X - pinnedEdge 7 = q11EdgeS001G020082P07U := by
  have hBridge1 : q11EdgeS001G020082X = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (626347703495425005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030380599479897313241 : Int) * 32 - (36 : Int) * 5010781627963400045000) * (626347703495425005625 : Int) = (799156408502634032827 : Int) * 5010781627963400045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G020082X - pinnedEdge 7) = N3.frac (799156408502634032827) (626347703495425005625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G020082P07U = N3.frac (799156408502634032827) (626347703495425005625) := rfl
  have hInt9 : (626347703495425005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (626347703495425005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (799156408502634032827 : Int) * 626347703495425005625 = (799156408502634032827 : Int) * 626347703495425005625 := rfl
  have hBridge12 : (q11EdgeS001G020082X - pinnedEdge 7) = q11EdgeS001G020082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G020082P07LogArgument_exact : q11EdgeS001G020082P07U ^ 2 + q11EdgeS001G020082Y ^ 2 = q11EdgeS001G020082P07LogArgument := by
  have hBridge1 : q11EdgeS001G020082P07U = N3.frac (799156408502634032827) (626347703495425005625) := rfl
  have hInt2 : (626347703495425005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (626347703495425005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (392311445673992837809407594948531281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (799156408502634032827 : Int) * (799156408502634032827 : Int) * (392311445673992837809407594948531281640625 : Int) = (638650965250828880677799781787933713611929 : Int) * 626347703495425005625 * 626347703495425005625 := rfl
  have hBridge6 : (q11EdgeS001G020082P07U * q11EdgeS001G020082P07U) = N3.frac (638650965250828880677799781787933713611929) (392311445673992837809407594948531281640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P07U ^ 2) = (q11EdgeS001G020082P07U * q11EdgeS001G020082P07U) := pow_two q11EdgeS001G020082P07U
  have hBridge8 : (q11EdgeS001G020082P07U ^ 2) = N3.frac (638650965250828880677799781787933713611929) (392311445673992837809407594948531281640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt10 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106339019370000000 : Int) * (106339019370000000 : Int) * (1004317300925421664792083443068240081 : Int) = (11307987040573235196900000000000000 : Int) * 1002156325592680009 * 1002156325592680009 := rfl
  have hBridge14 : (q11EdgeS001G020082Y * q11EdgeS001G020082Y) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G020082Y ^ 2) = (q11EdgeS001G020082Y * q11EdgeS001G020082Y) := pow_two q11EdgeS001G020082Y
  have hBridge16 : (q11EdgeS001G020082Y ^ 2) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := hBridge15.trans hBridge14
  have hInt17 : (392311445673992837809407594948531281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392311445673992837809407594948531281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((638650965250828880677799781787933713611929 : Int) * 1004317300925421664792083443068240081 + (11307987040573235196900000000000000 : Int) * 392311445673992837809407594948531281640625) * (392311445673992837809407594948531281640625 : Int) = (643068147688552800676588844287933713611929 : Int) * 392311445673992837809407594948531281640625 * 1004317300925421664792083443068240081 := rfl
  have hBridge21 : ((q11EdgeS001G020082P07U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = N3.frac (643068147688552800676588844287933713611929) (392311445673992837809407594948531281640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G020082P07LogArgument = N3.frac (643068147688552800676588844287933713611929) (392311445673992837809407594948531281640625) := rfl
  have hInt23 : (392311445673992837809407594948531281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (392311445673992837809407594948531281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (643068147688552800676588844287933713611929 : Int) * 392311445673992837809407594948531281640625 = (643068147688552800676588844287933713611929 : Int) * 392311445673992837809407594948531281640625 := rfl
  have hBridge26 : ((q11EdgeS001G020082P07U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = q11EdgeS001G020082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G020082P07AtanArgument_exact : q11EdgeS001G020082P07U / q11EdgeS001G020082Y = q11EdgeS001G020082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G020082P07U = N3.frac (799156408502634032827) (626347703495425005625) := rfl
  have hBridge2 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt3 : (626347703495425005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (66461887106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (106339019370000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (799156408502634032827 : Int) * 1002156325592680009 * (66461887106250000000 : Int) = (799156408502634032827 : Int) * 626347703495425005625 * (106339019370000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G020082P07U / q11EdgeS001G020082Y) = N3.frac (799156408502634032827) (66461887106250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G020082P07AtanArgument = N3.frac (799156408502634032827) (66461887106250000000) := rfl
  have hInt10 : (66461887106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (66461887106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (799156408502634032827 : Int) * 66461887106250000000 = (799156408502634032827 : Int) * 66461887106250000000 := rfl
  have hBridge13 : (q11EdgeS001G020082P07U / q11EdgeS001G020082Y) = q11EdgeS001G020082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G020082P07LogK : Int := 1
def q11EdgeS001G020082P07LogDown : Rat := ((901147434815 : Rat) / 1099511627776)
def q11EdgeS001G020082P07LogUp : Rat := ((14080428669 : Rat) / 17179869184)
def q11EdgeS001G020082P07LogY : Rat := ((-198364192961 : Rat) / 2000659062591)
theorem q11EdgeS001G020082P07LogK_exact : logRed q11EdgeS001G020082P07LogArgument = q11EdgeS001G020082P07LogK := by
  have hBridge1 : q11EdgeS001G020082P07LogArgument = N3.frac (643068147688552800676588844287933713611929) (392311445673992837809407594948531281640625) := rfl
  have hInt2 : (392311445673992837809407594948531281640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (98629231840902408246990110146839867914919 : Int) * 643068147688552800676588844287933713611929 + (-161670830987122902121418661180785233947182 : Int) * 392311445673992837809407594948531281640625 = 1 := rfl
  have hBridge4 : q11EdgeS001G020082P07LogArgument.num = (643068147688552800676588844287933713611929 : Int) ∧ q11EdgeS001G020082P07LogArgument.den = (392311445673992837809407594948531281640625 : Nat) := N3.canonical hInt2 (98629231840902408246990110146839867914919) (-161670830987122902121418661180785233947182) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 643068147688552800676588844287933713611929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (643068147688552800676588844287933713611929 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 643068147688552800676588844287933713611929 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 392311445673992837809407594948531281640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (392311445673992837809407594948531281640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 392311445673992837809407594948531281640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (392311445673992837809407594948531281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392311445673992837809407594948531281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (643068147688552800676588844287933713611929 : Int) * 1 * (392311445673992837809407594948531281640625 : Int) = (643068147688552800676588844287933713611929 : Int) * 392311445673992837809407594948531281640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G020082P07LogArgument / pow2z (0 : Int)) = N3.frac (643068147688552800676588844287933713611929) (392311445673992837809407594948531281640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (392311445673992837809407594948531281640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392311445673992837809407594948531281640624 rfl
  have hInt41 : (4 : Int) * 392311445673992837809407594948531281640625 < (643068147688552800676588844287933713611929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359958660369687050792136153069676014273286 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G020082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G020082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G020082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 643068147688552800676588844287933713611929 : Int) - (Nat.log2 392311445673992837809407594948531281640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G020082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G020082P07LogDown_exact : rdn (q11EdgeS001G020082P07LogArgument / pow2z q11EdgeS001G020082P07LogK) = q11EdgeS001G020082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G020082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G020082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P07LogArgument = N3.frac (643068147688552800676588844287933713611929) (392311445673992837809407594948531281640625) := rfl
  have hInt10 : (392311445673992837809407594948531281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784622891347985675618815189897062563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (643068147688552800676588844287933713611929 : Int) * 1 * (784622891347985675618815189897062563281250 : Int) = (643068147688552800676588844287933713611929 : Int) * 392311445673992837809407594948531281640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P07LogArgument / pow2z q11EdgeS001G020082P07LogK) = N3.frac (643068147688552800676588844287933713611929) (784622891347985675618815189897062563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784622891347985675618815189897062563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901147434815 : Int) * 784622891347985675618815189897062563281250 ≤ (643068147688552800676588844287933713611929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 572112652379878192813564284573616274621154 rfl
  have hInt18 : (643068147688552800676588844287933713611929 : Int) * 1099511627776 < ((901147434815 : Int)+1) * 784622891347985675618815189897062563281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212510238968107482805250905323446288660095 rfl
  have hBridge19 : (rdn (q11EdgeS001G020082P07LogArgument / pow2z q11EdgeS001G020082P07LogK)) = N3.frac (901147434815) 1099511627776 := root129_rdn_cert (901147434815 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082P07LogDown = N3.frac (901147434815) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901147434815 : Int) * 1099511627776 = (901147434815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G020082P07LogArgument / pow2z q11EdgeS001G020082P07LogK)) = q11EdgeS001G020082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082P07LogUp_exact : rup (q11EdgeS001G020082P07LogArgument / pow2z q11EdgeS001G020082P07LogK) = q11EdgeS001G020082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G020082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G020082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P07LogArgument = N3.frac (643068147688552800676588844287933713611929) (392311445673992837809407594948531281640625) := rfl
  have hInt10 : (392311445673992837809407594948531281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784622891347985675618815189897062563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (643068147688552800676588844287933713611929 : Int) * 1 * (784622891347985675618815189897062563281250 : Int) = (643068147688552800676588844287933713611929 : Int) * 392311445673992837809407594948531281640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P07LogArgument / pow2z q11EdgeS001G020082P07LogK) = N3.frac (643068147688552800676588844287933713611929) (784622891347985675618815189897062563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (784622891347985675618815189897062563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901147434816 : Int)-1) * 784622891347985675618815189897062563281250 < (643068147688552800676588844287933713611929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 572112652379878192813564284573616274621153 rfl
  have hInt18 : (643068147688552800676588844287933713611929 : Int) * 1099511627776 ≤ (901147434816 : Int) * 784622891347985675618815189897062563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212510238968107482805250905323446288660096 rfl
  have hBridge19 : (rup (q11EdgeS001G020082P07LogArgument / pow2z q11EdgeS001G020082P07LogK)) = N3.frac (901147434816) 1099511627776 := root129_rup_cert (901147434816 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082P07LogUp = N3.frac (14080428669) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901147434816 : Int) * 17179869184 = (14080428669 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G020082P07LogArgument / pow2z q11EdgeS001G020082P07LogK)) = q11EdgeS001G020082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082P07LogY_exact : logCoordinate q11EdgeS001G020082P07LogDown = q11EdgeS001G020082P07LogY := by
  have hBridge1 : q11EdgeS001G020082P07LogDown = N3.frac (901147434815) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((901147434815 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-198364192961 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G020082P07LogDown - (1 : Rat)) = N3.frac (-198364192961) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((901147434815 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2000659062591 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G020082P07LogDown + (1 : Rat)) = N3.frac (2000659062591) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-198364192961 : Int) * 1099511627776 * (2000659062591 : Int) = (-198364192961 : Int) * 1099511627776 * (2000659062591 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G020082P07LogDown - (1 : Rat)) / (q11EdgeS001G020082P07LogDown + (1 : Rat))) = N3.frac (-198364192961) (2000659062591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G020082P07LogDown = ((q11EdgeS001G020082P07LogDown - (1 : Rat)) / (q11EdgeS001G020082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G020082P07LogDown = N3.frac (-198364192961) (2000659062591) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G020082P07LogY = N3.frac (-198364192961) (2000659062591) := rfl
  have hInt23 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-198364192961 : Int) * 2000659062591 = (-198364192961 : Int) * 2000659062591 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G020082P07LogDown = q11EdgeS001G020082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G020082P07LogH0 : Rat := ((5153829973793007244167595937566622581289784060712658517058461927129824624187243045861530710580953531943116571431221043461436 : Rat) / 5136897043665563728080369050693761196625372512663029702909155271660353306637128673027388953411860552596299586368669194352005)
def q11EdgeS001G020082P07LogH1 : Rat := ((430333897490640334719929762144640489537282455235415736318493784683818069278282609755044695703782711 : Rat) / 1283378294928930273896170807209983750978994086563081291161977066648834692977968706404130756743257605)
def q11EdgeS001G020082P07LogH2 : Rat := ((64580403432930415467416249404500455898038140863615910740424808185665689056 : Rat) / 320633221552633422109169312558261194636321655030336232763917289133805635205)
def q11EdgeS001G020082P07LogH3 : Rat := ((2306369071345256806097733935571249526997511889043 : Rat) / 16021100429926343070780835748708141430187554824961)
def q11EdgeS001G020082P07LogH4 : Rat := ((448314532418627343328220 : Rat) / 4002636684727498855633281)
def q11EdgeS001G020082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082P07LogP1 : Rat := ((39348353049068841947521 : Rat) / 4002636684727498855633281)
def q11EdgeS001G020082P07LogP2 : Rat := ((1548292887674165230912278815896796484118045441 : Rat) / 16021100429926343070780835748708141430187554824961)
def q11EdgeS001G020082P07LogP3 : Rat := ((60922775167565341480017357627604767550377260688404571403218415301761 : Rat) / 64126644310526684421833862511652238927264331006067246552783457826761127041)
def q11EdgeS001G020082P07LogP4 : Rat := ((2397210866022405232822886381798591261211792003177484331223430423989752558895993614140884481 : Rat) / 256675658985786054779234161441996750195798817312616258232395413329766938595593741280826151348651521)
def q11EdgeS001G020082P07LogP5 : Rat := ((94326299489313668109895461621273365487991295492178654660594306265615426024564619725966294837594970461941525321601 : Rat) / 1027379408733112745616073810138752239325074502532605940581831054332070661327425734605477790682372110519259917273733838870401)
def q11EdgeS001G020082P07LogP6 : Rat := ((3711584534117716221648672614997023748791621435469247271086891397908769567773720102136902537152161308873426282522323937525409348689701121 : Rat) / 4112226510528804385265393594876535182237613088666216274143349209937774495196921128430796714831648467788938993258470670900595693414282660104541415681)
theorem q11EdgeS001G020082P07LogH6_exact : hsum (q11EdgeS001G020082P07LogY ^ 2) 6 0 = q11EdgeS001G020082P07LogH6 := by
  have hBridge1 : q11EdgeS001G020082P07LogY = N3.frac (-198364192961) (2000659062591) := rfl
  have hInt2 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198364192961 : Int) * (-198364192961 : Int) * (4002636684727498855633281 : Int) = (39348353049068841947521 : Int) * 2000659062591 * 2000659062591 := rfl
  have hBridge6 : (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) = N3.frac (39348353049068841947521) (4002636684727498855633281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P07LogY ^ 2) = (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) := pow_two q11EdgeS001G020082P07LogY
  have hBridge8 : (q11EdgeS001G020082P07LogY ^ 2) = N3.frac (39348353049068841947521) (4002636684727498855633281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G020082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G020082P07LogH5_exact : hsum (q11EdgeS001G020082P07LogY ^ 2) 5 1 = q11EdgeS001G020082P07LogH5 := by
  have hBridge1 : q11EdgeS001G020082P07LogY = N3.frac (-198364192961) (2000659062591) := rfl
  have hInt2 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198364192961 : Int) * (-198364192961 : Int) * (4002636684727498855633281 : Int) = (39348353049068841947521 : Int) * 2000659062591 * 2000659062591 := rfl
  have hBridge6 : (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) = N3.frac (39348353049068841947521) (4002636684727498855633281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P07LogY ^ 2) = (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) := pow_two q11EdgeS001G020082P07LogY
  have hBridge8 : (q11EdgeS001G020082P07LogY ^ 2) = N3.frac (39348353049068841947521) (4002636684727498855633281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39348353049068841947521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4002636684727498855633281 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G020082P07LogY ^ 2) * q11EdgeS001G020082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082P07LogY ^ 2) * q11EdgeS001G020082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082P07LogY ^ 2) * q11EdgeS001G020082P07LogH6)) = q11EdgeS001G020082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P07LogY ^ 2) 5 0 q11EdgeS001G020082P07LogH6 q11EdgeS001G020082P07LogH5 q11EdgeS001G020082P07LogH6_exact hBridge32
theorem q11EdgeS001G020082P07LogH4_exact : hsum (q11EdgeS001G020082P07LogY ^ 2) 4 2 = q11EdgeS001G020082P07LogH4 := by
  have hBridge1 : q11EdgeS001G020082P07LogY = N3.frac (-198364192961) (2000659062591) := rfl
  have hInt2 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198364192961 : Int) * (-198364192961 : Int) * (4002636684727498855633281 : Int) = (39348353049068841947521 : Int) * 2000659062591 * 2000659062591 := rfl
  have hBridge6 : (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) = N3.frac (39348353049068841947521) (4002636684727498855633281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P07LogY ^ 2) = (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) := pow_two q11EdgeS001G020082P07LogY
  have hBridge8 : (q11EdgeS001G020082P07LogY ^ 2) = N3.frac (39348353049068841947521) (4002636684727498855633281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P07LogH4 = N3.frac (448314532418627343328220) (4002636684727498855633281) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39348353049068841947521 : Int) * (1 : Int) * (4002636684727498855633281 : Int) = (3577123004460803813411 : Int) * 4002636684727498855633281 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G020082P07LogY ^ 2) * q11EdgeS001G020082P07LogH5) = N3.frac (3577123004460803813411) (4002636684727498855633281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4002636684727498855633281 + (3577123004460803813411 : Int) * 9) * (4002636684727498855633281 : Int) = (448314532418627343328220 : Int) * 9 * 4002636684727498855633281 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082P07LogY ^ 2) * q11EdgeS001G020082P07LogH5)) = N3.frac (448314532418627343328220) (4002636684727498855633281) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (448314532418627343328220 : Int) * 4002636684727498855633281 = (448314532418627343328220 : Int) * 4002636684727498855633281 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082P07LogY ^ 2) * q11EdgeS001G020082P07LogH5)) = q11EdgeS001G020082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P07LogY ^ 2) 4 1 q11EdgeS001G020082P07LogH5 q11EdgeS001G020082P07LogH4 q11EdgeS001G020082P07LogH5_exact hBridge32
theorem q11EdgeS001G020082P07LogH3_exact : hsum (q11EdgeS001G020082P07LogY ^ 2) 3 3 = q11EdgeS001G020082P07LogH3 := by
  have hBridge1 : q11EdgeS001G020082P07LogY = N3.frac (-198364192961) (2000659062591) := rfl
  have hInt2 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198364192961 : Int) * (-198364192961 : Int) * (4002636684727498855633281 : Int) = (39348353049068841947521 : Int) * 2000659062591 * 2000659062591 := rfl
  have hBridge6 : (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) = N3.frac (39348353049068841947521) (4002636684727498855633281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P07LogY ^ 2) = (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) := pow_two q11EdgeS001G020082P07LogY
  have hBridge8 : (q11EdgeS001G020082P07LogY ^ 2) = N3.frac (39348353049068841947521) (4002636684727498855633281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P07LogH3 = N3.frac (2306369071345256806097733935571249526997511889043) (16021100429926343070780835748708141430187554824961) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P07LogH4 = N3.frac (448314532418627343328220) (4002636684727498855633281) := rfl
  have hInt19 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16021100429926343070780835748708141430187554824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39348353049068841947521 : Int) * (448314532418627343328220 : Int) * (16021100429926343070780835748708141430187554824961 : Int) = (17640438498636367414757400041515036970718342620 : Int) * 4002636684727498855633281 * 4002636684727498855633281 := rfl
  have hBridge23 : ((q11EdgeS001G020082P07LogY ^ 2) * q11EdgeS001G020082P07LogH4) = N3.frac (17640438498636367414757400041515036970718342620) (16021100429926343070780835748708141430187554824961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16021100429926343070780835748708141430187554824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16021100429926343070780835748708141430187554824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16021100429926343070780835748708141430187554824961 + (17640438498636367414757400041515036970718342620 : Int) * 7) * (16021100429926343070780835748708141430187554824961 : Int) = (2306369071345256806097733935571249526997511889043 : Int) * 7 * 16021100429926343070780835748708141430187554824961 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082P07LogY ^ 2) * q11EdgeS001G020082P07LogH4)) = N3.frac (2306369071345256806097733935571249526997511889043) (16021100429926343070780835748708141430187554824961) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16021100429926343070780835748708141430187554824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16021100429926343070780835748708141430187554824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2306369071345256806097733935571249526997511889043 : Int) * 16021100429926343070780835748708141430187554824961 = (2306369071345256806097733935571249526997511889043 : Int) * 16021100429926343070780835748708141430187554824961 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082P07LogY ^ 2) * q11EdgeS001G020082P07LogH4)) = q11EdgeS001G020082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P07LogY ^ 2) 3 2 q11EdgeS001G020082P07LogH4 q11EdgeS001G020082P07LogH3 q11EdgeS001G020082P07LogH4_exact hBridge32
theorem q11EdgeS001G020082P07LogH2_exact : hsum (q11EdgeS001G020082P07LogY ^ 2) 2 4 = q11EdgeS001G020082P07LogH2 := by
  have hBridge1 : q11EdgeS001G020082P07LogY = N3.frac (-198364192961) (2000659062591) := rfl
  have hInt2 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198364192961 : Int) * (-198364192961 : Int) * (4002636684727498855633281 : Int) = (39348353049068841947521 : Int) * 2000659062591 * 2000659062591 := rfl
  have hBridge6 : (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) = N3.frac (39348353049068841947521) (4002636684727498855633281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P07LogY ^ 2) = (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) := pow_two q11EdgeS001G020082P07LogY
  have hBridge8 : (q11EdgeS001G020082P07LogY ^ 2) = N3.frac (39348353049068841947521) (4002636684727498855633281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P07LogH2 = N3.frac (64580403432930415467416249404500455898038140863615910740424808185665689056) (320633221552633422109169312558261194636321655030336232763917289133805635205) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P07LogH3 = N3.frac (2306369071345256806097733935571249526997511889043) (16021100429926343070780835748708141430187554824961) := rfl
  have hInt19 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16021100429926343070780835748708141430187554824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64126644310526684421833862511652238927264331006067246552783457826761127041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39348353049068841947521 : Int) * (2306369071345256806097733935571249526997511889043 : Int) * (64126644310526684421833862511652238927264331006067246552783457826761127041 : Int) = (90751824480746209116477378569643394154761971509732837528270071780912403 : Int) * 4002636684727498855633281 * 16021100429926343070780835748708141430187554824961 := rfl
  have hBridge23 : ((q11EdgeS001G020082P07LogY ^ 2) * q11EdgeS001G020082P07LogH3) = N3.frac (90751824480746209116477378569643394154761971509732837528270071780912403) (64126644310526684421833862511652238927264331006067246552783457826761127041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64126644310526684421833862511652238927264331006067246552783457826761127041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (320633221552633422109169312558261194636321655030336232763917289133805635205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64126644310526684421833862511652238927264331006067246552783457826761127041 + (90751824480746209116477378569643394154761971509732837528270071780912403 : Int) * 5) * (320633221552633422109169312558261194636321655030336232763917289133805635205 : Int) = (64580403432930415467416249404500455898038140863615910740424808185665689056 : Int) * 5 * 64126644310526684421833862511652238927264331006067246552783457826761127041 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082P07LogY ^ 2) * q11EdgeS001G020082P07LogH3)) = N3.frac (64580403432930415467416249404500455898038140863615910740424808185665689056) (320633221552633422109169312558261194636321655030336232763917289133805635205) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (320633221552633422109169312558261194636321655030336232763917289133805635205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (320633221552633422109169312558261194636321655030336232763917289133805635205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64580403432930415467416249404500455898038140863615910740424808185665689056 : Int) * 320633221552633422109169312558261194636321655030336232763917289133805635205 = (64580403432930415467416249404500455898038140863615910740424808185665689056 : Int) * 320633221552633422109169312558261194636321655030336232763917289133805635205 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082P07LogY ^ 2) * q11EdgeS001G020082P07LogH3)) = q11EdgeS001G020082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P07LogY ^ 2) 2 3 q11EdgeS001G020082P07LogH3 q11EdgeS001G020082P07LogH2 q11EdgeS001G020082P07LogH3_exact hBridge32
theorem q11EdgeS001G020082P07LogH1_exact : hsum (q11EdgeS001G020082P07LogY ^ 2) 1 5 = q11EdgeS001G020082P07LogH1 := by
  have hBridge1 : q11EdgeS001G020082P07LogY = N3.frac (-198364192961) (2000659062591) := rfl
  have hInt2 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198364192961 : Int) * (-198364192961 : Int) * (4002636684727498855633281 : Int) = (39348353049068841947521 : Int) * 2000659062591 * 2000659062591 := rfl
  have hBridge6 : (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) = N3.frac (39348353049068841947521) (4002636684727498855633281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P07LogY ^ 2) = (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) := pow_two q11EdgeS001G020082P07LogY
  have hBridge8 : (q11EdgeS001G020082P07LogY ^ 2) = N3.frac (39348353049068841947521) (4002636684727498855633281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P07LogH1 = N3.frac (430333897490640334719929762144640489537282455235415736318493784683818069278282609755044695703782711) (1283378294928930273896170807209983750978994086563081291161977066648834692977968706404130756743257605) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P07LogH2 = N3.frac (64580403432930415467416249404500455898038140863615910740424808185665689056) (320633221552633422109169312558261194636321655030336232763917289133805635205) := rfl
  have hInt19 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (320633221552633422109169312558261194636321655030336232763917289133805635205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1283378294928930273896170807209983750978994086563081291161977066648834692977968706404130756743257605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39348353049068841947521 : Int) * (64580403432930415467416249404500455898038140863615910740424808185665689056 : Int) * (1283378294928930273896170807209983750978994086563081291161977066648834692977968706404130756743257605 : Int) = (2541132514330243421206159741312572544284426381055305931168095800873171618959707620334443456030176 : Int) * 4002636684727498855633281 * 320633221552633422109169312558261194636321655030336232763917289133805635205 := rfl
  have hBridge23 : ((q11EdgeS001G020082P07LogY ^ 2) * q11EdgeS001G020082P07LogH2) = N3.frac (2541132514330243421206159741312572544284426381055305931168095800873171618959707620334443456030176) (1283378294928930273896170807209983750978994086563081291161977066648834692977968706404130756743257605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1283378294928930273896170807209983750978994086563081291161977066648834692977968706404130756743257605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1283378294928930273896170807209983750978994086563081291161977066648834692977968706404130756743257605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1283378294928930273896170807209983750978994086563081291161977066648834692977968706404130756743257605 + (2541132514330243421206159741312572544284426381055305931168095800873171618959707620334443456030176 : Int) * 3) * (1283378294928930273896170807209983750978994086563081291161977066648834692977968706404130756743257605 : Int) = (430333897490640334719929762144640489537282455235415736318493784683818069278282609755044695703782711 : Int) * 3 * 1283378294928930273896170807209983750978994086563081291161977066648834692977968706404130756743257605 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082P07LogY ^ 2) * q11EdgeS001G020082P07LogH2)) = N3.frac (430333897490640334719929762144640489537282455235415736318493784683818069278282609755044695703782711) (1283378294928930273896170807209983750978994086563081291161977066648834692977968706404130756743257605) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1283378294928930273896170807209983750978994086563081291161977066648834692977968706404130756743257605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1283378294928930273896170807209983750978994086563081291161977066648834692977968706404130756743257605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (430333897490640334719929762144640489537282455235415736318493784683818069278282609755044695703782711 : Int) * 1283378294928930273896170807209983750978994086563081291161977066648834692977968706404130756743257605 = (430333897490640334719929762144640489537282455235415736318493784683818069278282609755044695703782711 : Int) * 1283378294928930273896170807209983750978994086563081291161977066648834692977968706404130756743257605 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082P07LogY ^ 2) * q11EdgeS001G020082P07LogH2)) = q11EdgeS001G020082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P07LogY ^ 2) 1 4 q11EdgeS001G020082P07LogH2 q11EdgeS001G020082P07LogH1 q11EdgeS001G020082P07LogH2_exact hBridge32
theorem q11EdgeS001G020082P07LogH0_exact : hsum (q11EdgeS001G020082P07LogY ^ 2) 0 6 = q11EdgeS001G020082P07LogH0 := by
  have hBridge1 : q11EdgeS001G020082P07LogY = N3.frac (-198364192961) (2000659062591) := rfl
  have hInt2 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198364192961 : Int) * (-198364192961 : Int) * (4002636684727498855633281 : Int) = (39348353049068841947521 : Int) * 2000659062591 * 2000659062591 := rfl
  have hBridge6 : (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) = N3.frac (39348353049068841947521) (4002636684727498855633281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P07LogY ^ 2) = (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) := pow_two q11EdgeS001G020082P07LogY
  have hBridge8 : (q11EdgeS001G020082P07LogY ^ 2) = N3.frac (39348353049068841947521) (4002636684727498855633281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P07LogH0 = N3.frac (5153829973793007244167595937566622581289784060712658517058461927129824624187243045861530710580953531943116571431221043461436) (5136897043665563728080369050693761196625372512663029702909155271660353306637128673027388953411860552596299586368669194352005) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P07LogH1 = N3.frac (430333897490640334719929762144640489537282455235415736318493784683818069278282609755044695703782711) (1283378294928930273896170807209983750978994086563081291161977066648834692977968706404130756743257605) := rfl
  have hInt19 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1283378294928930273896170807209983750978994086563081291161977066648834692977968706404130756743257605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5136897043665563728080369050693761196625372512663029702909155271660353306637128673027388953411860552596299586368669194352005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39348353049068841947521 : Int) * (430333897490640334719929762144640489537282455235415736318493784683818069278282609755044695703782711 : Int) * (5136897043665563728080369050693761196625372512663029702909155271660353306637128673027388953411860552596299586368669194352005 : Int) = (16932930127443516087226886872861384664411548049628814149306655469471317550114372834141757169092979346816985062551849109431 : Int) * 4002636684727498855633281 * 1283378294928930273896170807209983750978994086563081291161977066648834692977968706404130756743257605 := rfl
  have hBridge23 : ((q11EdgeS001G020082P07LogY ^ 2) * q11EdgeS001G020082P07LogH1) = N3.frac (16932930127443516087226886872861384664411548049628814149306655469471317550114372834141757169092979346816985062551849109431) (5136897043665563728080369050693761196625372512663029702909155271660353306637128673027388953411860552596299586368669194352005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5136897043665563728080369050693761196625372512663029702909155271660353306637128673027388953411860552596299586368669194352005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5136897043665563728080369050693761196625372512663029702909155271660353306637128673027388953411860552596299586368669194352005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5136897043665563728080369050693761196625372512663029702909155271660353306637128673027388953411860552596299586368669194352005 + (16932930127443516087226886872861384664411548049628814149306655469471317550114372834141757169092979346816985062551849109431 : Int) * 1) * (5136897043665563728080369050693761196625372512663029702909155271660353306637128673027388953411860552596299586368669194352005 : Int) = (5153829973793007244167595937566622581289784060712658517058461927129824624187243045861530710580953531943116571431221043461436 : Int) * 1 * 5136897043665563728080369050693761196625372512663029702909155271660353306637128673027388953411860552596299586368669194352005 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082P07LogY ^ 2) * q11EdgeS001G020082P07LogH1)) = N3.frac (5153829973793007244167595937566622581289784060712658517058461927129824624187243045861530710580953531943116571431221043461436) (5136897043665563728080369050693761196625372512663029702909155271660353306637128673027388953411860552596299586368669194352005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5136897043665563728080369050693761196625372512663029702909155271660353306637128673027388953411860552596299586368669194352005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5136897043665563728080369050693761196625372512663029702909155271660353306637128673027388953411860552596299586368669194352005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5153829973793007244167595937566622581289784060712658517058461927129824624187243045861530710580953531943116571431221043461436 : Int) * 5136897043665563728080369050693761196625372512663029702909155271660353306637128673027388953411860552596299586368669194352005 = (5153829973793007244167595937566622581289784060712658517058461927129824624187243045861530710580953531943116571431221043461436 : Int) * 5136897043665563728080369050693761196625372512663029702909155271660353306637128673027388953411860552596299586368669194352005 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082P07LogY ^ 2) * q11EdgeS001G020082P07LogH1)) = q11EdgeS001G020082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P07LogY ^ 2) 0 5 q11EdgeS001G020082P07LogH1 q11EdgeS001G020082P07LogH0 q11EdgeS001G020082P07LogH1_exact hBridge32
theorem q11EdgeS001G020082P07LogP0_exact : (q11EdgeS001G020082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G020082P07LogP0 := by
  have hBridge1 : q11EdgeS001G020082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G020082P07LogP1_exact : (q11EdgeS001G020082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G020082P07LogP1 := by
  have hBridge1 : q11EdgeS001G020082P07LogP1 = N3.frac (39348353049068841947521) (4002636684727498855633281) := rfl
  have hBridge2 : q11EdgeS001G020082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082P07LogY = N3.frac (-198364192961) (2000659062591) := rfl
  have hInt4 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198364192961 : Int) * (-198364192961 : Int) * (4002636684727498855633281 : Int) = (39348353049068841947521 : Int) * 2000659062591 * 2000659062591 := rfl
  have hBridge8 : (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) = N3.frac (39348353049068841947521) (4002636684727498855633281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P07LogY ^ 2) = (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) := pow_two q11EdgeS001G020082P07LogY
  have hBridge10 : (q11EdgeS001G020082P07LogY ^ 2) = N3.frac (39348353049068841947521) (4002636684727498855633281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39348353049068841947521 : Int) * (4002636684727498855633281 : Int) = (39348353049068841947521 : Int) * 1 * 4002636684727498855633281 := rfl
  have hBridge15 : (q11EdgeS001G020082P07LogP0 * (q11EdgeS001G020082P07LogY ^ 2)) = N3.frac (39348353049068841947521) (4002636684727498855633281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39348353049068841947521 : Int) * 4002636684727498855633281 = (39348353049068841947521 : Int) * 4002636684727498855633281 := rfl
  have hBridge19 : (q11EdgeS001G020082P07LogP0 * (q11EdgeS001G020082P07LogY ^ 2)) = q11EdgeS001G020082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P07LogY ^ 2) 0 q11EdgeS001G020082P07LogP0 q11EdgeS001G020082P07LogP1 q11EdgeS001G020082P07LogP0_exact hBridge19
theorem q11EdgeS001G020082P07LogP2_exact : (q11EdgeS001G020082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G020082P07LogP2 := by
  have hBridge1 : q11EdgeS001G020082P07LogP2 = N3.frac (1548292887674165230912278815896796484118045441) (16021100429926343070780835748708141430187554824961) := rfl
  have hBridge2 : q11EdgeS001G020082P07LogP1 = N3.frac (39348353049068841947521) (4002636684727498855633281) := rfl
  have hBridge3 : q11EdgeS001G020082P07LogY = N3.frac (-198364192961) (2000659062591) := rfl
  have hInt4 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198364192961 : Int) * (-198364192961 : Int) * (4002636684727498855633281 : Int) = (39348353049068841947521 : Int) * 2000659062591 * 2000659062591 := rfl
  have hBridge8 : (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) = N3.frac (39348353049068841947521) (4002636684727498855633281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P07LogY ^ 2) = (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) := pow_two q11EdgeS001G020082P07LogY
  have hBridge10 : (q11EdgeS001G020082P07LogY ^ 2) = N3.frac (39348353049068841947521) (4002636684727498855633281) := hBridge9.trans hBridge8
  have hInt11 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16021100429926343070780835748708141430187554824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39348353049068841947521 : Int) * (39348353049068841947521 : Int) * (16021100429926343070780835748708141430187554824961 : Int) = (1548292887674165230912278815896796484118045441 : Int) * 4002636684727498855633281 * 4002636684727498855633281 := rfl
  have hBridge15 : (q11EdgeS001G020082P07LogP1 * (q11EdgeS001G020082P07LogY ^ 2)) = N3.frac (1548292887674165230912278815896796484118045441) (16021100429926343070780835748708141430187554824961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16021100429926343070780835748708141430187554824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16021100429926343070780835748708141430187554824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1548292887674165230912278815896796484118045441 : Int) * 16021100429926343070780835748708141430187554824961 = (1548292887674165230912278815896796484118045441 : Int) * 16021100429926343070780835748708141430187554824961 := rfl
  have hBridge19 : (q11EdgeS001G020082P07LogP1 * (q11EdgeS001G020082P07LogY ^ 2)) = q11EdgeS001G020082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P07LogY ^ 2) 1 q11EdgeS001G020082P07LogP1 q11EdgeS001G020082P07LogP2 q11EdgeS001G020082P07LogP1_exact hBridge19
theorem q11EdgeS001G020082P07LogP3_exact : (q11EdgeS001G020082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G020082P07LogP3 := by
  have hBridge1 : q11EdgeS001G020082P07LogP3 = N3.frac (60922775167565341480017357627604767550377260688404571403218415301761) (64126644310526684421833862511652238927264331006067246552783457826761127041) := rfl
  have hBridge2 : q11EdgeS001G020082P07LogP2 = N3.frac (1548292887674165230912278815896796484118045441) (16021100429926343070780835748708141430187554824961) := rfl
  have hBridge3 : q11EdgeS001G020082P07LogY = N3.frac (-198364192961) (2000659062591) := rfl
  have hInt4 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198364192961 : Int) * (-198364192961 : Int) * (4002636684727498855633281 : Int) = (39348353049068841947521 : Int) * 2000659062591 * 2000659062591 := rfl
  have hBridge8 : (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) = N3.frac (39348353049068841947521) (4002636684727498855633281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P07LogY ^ 2) = (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) := pow_two q11EdgeS001G020082P07LogY
  have hBridge10 : (q11EdgeS001G020082P07LogY ^ 2) = N3.frac (39348353049068841947521) (4002636684727498855633281) := hBridge9.trans hBridge8
  have hInt11 : (16021100429926343070780835748708141430187554824961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64126644310526684421833862511652238927264331006067246552783457826761127041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1548292887674165230912278815896796484118045441 : Int) * (39348353049068841947521 : Int) * (64126644310526684421833862511652238927264331006067246552783457826761127041 : Int) = (60922775167565341480017357627604767550377260688404571403218415301761 : Int) * 16021100429926343070780835748708141430187554824961 * 4002636684727498855633281 := rfl
  have hBridge15 : (q11EdgeS001G020082P07LogP2 * (q11EdgeS001G020082P07LogY ^ 2)) = N3.frac (60922775167565341480017357627604767550377260688404571403218415301761) (64126644310526684421833862511652238927264331006067246552783457826761127041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64126644310526684421833862511652238927264331006067246552783457826761127041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64126644310526684421833862511652238927264331006067246552783457826761127041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60922775167565341480017357627604767550377260688404571403218415301761 : Int) * 64126644310526684421833862511652238927264331006067246552783457826761127041 = (60922775167565341480017357627604767550377260688404571403218415301761 : Int) * 64126644310526684421833862511652238927264331006067246552783457826761127041 := rfl
  have hBridge19 : (q11EdgeS001G020082P07LogP2 * (q11EdgeS001G020082P07LogY ^ 2)) = q11EdgeS001G020082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P07LogY ^ 2) 2 q11EdgeS001G020082P07LogP2 q11EdgeS001G020082P07LogP3 q11EdgeS001G020082P07LogP2_exact hBridge19
theorem q11EdgeS001G020082P07LogP4_exact : (q11EdgeS001G020082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G020082P07LogP4 := by
  have hBridge1 : q11EdgeS001G020082P07LogP4 = N3.frac (2397210866022405232822886381798591261211792003177484331223430423989752558895993614140884481) (256675658985786054779234161441996750195798817312616258232395413329766938595593741280826151348651521) := rfl
  have hBridge2 : q11EdgeS001G020082P07LogP3 = N3.frac (60922775167565341480017357627604767550377260688404571403218415301761) (64126644310526684421833862511652238927264331006067246552783457826761127041) := rfl
  have hBridge3 : q11EdgeS001G020082P07LogY = N3.frac (-198364192961) (2000659062591) := rfl
  have hInt4 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198364192961 : Int) * (-198364192961 : Int) * (4002636684727498855633281 : Int) = (39348353049068841947521 : Int) * 2000659062591 * 2000659062591 := rfl
  have hBridge8 : (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) = N3.frac (39348353049068841947521) (4002636684727498855633281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P07LogY ^ 2) = (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) := pow_two q11EdgeS001G020082P07LogY
  have hBridge10 : (q11EdgeS001G020082P07LogY ^ 2) = N3.frac (39348353049068841947521) (4002636684727498855633281) := hBridge9.trans hBridge8
  have hInt11 : (64126644310526684421833862511652238927264331006067246552783457826761127041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (256675658985786054779234161441996750195798817312616258232395413329766938595593741280826151348651521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60922775167565341480017357627604767550377260688404571403218415301761 : Int) * (39348353049068841947521 : Int) * (256675658985786054779234161441996750195798817312616258232395413329766938595593741280826151348651521 : Int) = (2397210866022405232822886381798591261211792003177484331223430423989752558895993614140884481 : Int) * 64126644310526684421833862511652238927264331006067246552783457826761127041 * 4002636684727498855633281 := rfl
  have hBridge15 : (q11EdgeS001G020082P07LogP3 * (q11EdgeS001G020082P07LogY ^ 2)) = N3.frac (2397210866022405232822886381798591261211792003177484331223430423989752558895993614140884481) (256675658985786054779234161441996750195798817312616258232395413329766938595593741280826151348651521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (256675658985786054779234161441996750195798817312616258232395413329766938595593741280826151348651521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (256675658985786054779234161441996750195798817312616258232395413329766938595593741280826151348651521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2397210866022405232822886381798591261211792003177484331223430423989752558895993614140884481 : Int) * 256675658985786054779234161441996750195798817312616258232395413329766938595593741280826151348651521 = (2397210866022405232822886381798591261211792003177484331223430423989752558895993614140884481 : Int) * 256675658985786054779234161441996750195798817312616258232395413329766938595593741280826151348651521 := rfl
  have hBridge19 : (q11EdgeS001G020082P07LogP3 * (q11EdgeS001G020082P07LogY ^ 2)) = q11EdgeS001G020082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P07LogY ^ 2) 3 q11EdgeS001G020082P07LogP3 q11EdgeS001G020082P07LogP4 q11EdgeS001G020082P07LogP3_exact hBridge19
theorem q11EdgeS001G020082P07LogP5_exact : (q11EdgeS001G020082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G020082P07LogP5 := by
  have hBridge1 : q11EdgeS001G020082P07LogP5 = N3.frac (94326299489313668109895461621273365487991295492178654660594306265615426024564619725966294837594970461941525321601) (1027379408733112745616073810138752239325074502532605940581831054332070661327425734605477790682372110519259917273733838870401) := rfl
  have hBridge2 : q11EdgeS001G020082P07LogP4 = N3.frac (2397210866022405232822886381798591261211792003177484331223430423989752558895993614140884481) (256675658985786054779234161441996750195798817312616258232395413329766938595593741280826151348651521) := rfl
  have hBridge3 : q11EdgeS001G020082P07LogY = N3.frac (-198364192961) (2000659062591) := rfl
  have hInt4 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198364192961 : Int) * (-198364192961 : Int) * (4002636684727498855633281 : Int) = (39348353049068841947521 : Int) * 2000659062591 * 2000659062591 := rfl
  have hBridge8 : (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) = N3.frac (39348353049068841947521) (4002636684727498855633281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P07LogY ^ 2) = (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) := pow_two q11EdgeS001G020082P07LogY
  have hBridge10 : (q11EdgeS001G020082P07LogY ^ 2) = N3.frac (39348353049068841947521) (4002636684727498855633281) := hBridge9.trans hBridge8
  have hInt11 : (256675658985786054779234161441996750195798817312616258232395413329766938595593741280826151348651521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1027379408733112745616073810138752239325074502532605940581831054332070661327425734605477790682372110519259917273733838870401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2397210866022405232822886381798591261211792003177484331223430423989752558895993614140884481 : Int) * (39348353049068841947521 : Int) * (1027379408733112745616073810138752239325074502532605940581831054332070661327425734605477790682372110519259917273733838870401 : Int) = (94326299489313668109895461621273365487991295492178654660594306265615426024564619725966294837594970461941525321601 : Int) * 256675658985786054779234161441996750195798817312616258232395413329766938595593741280826151348651521 * 4002636684727498855633281 := rfl
  have hBridge15 : (q11EdgeS001G020082P07LogP4 * (q11EdgeS001G020082P07LogY ^ 2)) = N3.frac (94326299489313668109895461621273365487991295492178654660594306265615426024564619725966294837594970461941525321601) (1027379408733112745616073810138752239325074502532605940581831054332070661327425734605477790682372110519259917273733838870401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1027379408733112745616073810138752239325074502532605940581831054332070661327425734605477790682372110519259917273733838870401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1027379408733112745616073810138752239325074502532605940581831054332070661327425734605477790682372110519259917273733838870401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94326299489313668109895461621273365487991295492178654660594306265615426024564619725966294837594970461941525321601 : Int) * 1027379408733112745616073810138752239325074502532605940581831054332070661327425734605477790682372110519259917273733838870401 = (94326299489313668109895461621273365487991295492178654660594306265615426024564619725966294837594970461941525321601 : Int) * 1027379408733112745616073810138752239325074502532605940581831054332070661327425734605477790682372110519259917273733838870401 := rfl
  have hBridge19 : (q11EdgeS001G020082P07LogP4 * (q11EdgeS001G020082P07LogY ^ 2)) = q11EdgeS001G020082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P07LogY ^ 2) 4 q11EdgeS001G020082P07LogP4 q11EdgeS001G020082P07LogP5 q11EdgeS001G020082P07LogP4_exact hBridge19
theorem q11EdgeS001G020082P07LogP6_exact : (q11EdgeS001G020082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G020082P07LogP6 := by
  have hBridge1 : q11EdgeS001G020082P07LogP6 = N3.frac (3711584534117716221648672614997023748791621435469247271086891397908769567773720102136902537152161308873426282522323937525409348689701121) (4112226510528804385265393594876535182237613088666216274143349209937774495196921128430796714831648467788938993258470670900595693414282660104541415681) := rfl
  have hBridge2 : q11EdgeS001G020082P07LogP5 = N3.frac (94326299489313668109895461621273365487991295492178654660594306265615426024564619725966294837594970461941525321601) (1027379408733112745616073810138752239325074502532605940581831054332070661327425734605477790682372110519259917273733838870401) := rfl
  have hBridge3 : q11EdgeS001G020082P07LogY = N3.frac (-198364192961) (2000659062591) := rfl
  have hInt4 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198364192961 : Int) * (-198364192961 : Int) * (4002636684727498855633281 : Int) = (39348353049068841947521 : Int) * 2000659062591 * 2000659062591 := rfl
  have hBridge8 : (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) = N3.frac (39348353049068841947521) (4002636684727498855633281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P07LogY ^ 2) = (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) := pow_two q11EdgeS001G020082P07LogY
  have hBridge10 : (q11EdgeS001G020082P07LogY ^ 2) = N3.frac (39348353049068841947521) (4002636684727498855633281) := hBridge9.trans hBridge8
  have hInt11 : (1027379408733112745616073810138752239325074502532605940581831054332070661327425734605477790682372110519259917273733838870401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4112226510528804385265393594876535182237613088666216274143349209937774495196921128430796714831648467788938993258470670900595693414282660104541415681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94326299489313668109895461621273365487991295492178654660594306265615426024564619725966294837594970461941525321601 : Int) * (39348353049068841947521 : Int) * (4112226510528804385265393594876535182237613088666216274143349209937774495196921128430796714831648467788938993258470670900595693414282660104541415681 : Int) = (3711584534117716221648672614997023748791621435469247271086891397908769567773720102136902537152161308873426282522323937525409348689701121 : Int) * 1027379408733112745616073810138752239325074502532605940581831054332070661327425734605477790682372110519259917273733838870401 * 4002636684727498855633281 := rfl
  have hBridge15 : (q11EdgeS001G020082P07LogP5 * (q11EdgeS001G020082P07LogY ^ 2)) = N3.frac (3711584534117716221648672614997023748791621435469247271086891397908769567773720102136902537152161308873426282522323937525409348689701121) (4112226510528804385265393594876535182237613088666216274143349209937774495196921128430796714831648467788938993258470670900595693414282660104541415681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4112226510528804385265393594876535182237613088666216274143349209937774495196921128430796714831648467788938993258470670900595693414282660104541415681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4112226510528804385265393594876535182237613088666216274143349209937774495196921128430796714831648467788938993258470670900595693414282660104541415681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3711584534117716221648672614997023748791621435469247271086891397908769567773720102136902537152161308873426282522323937525409348689701121 : Int) * 4112226510528804385265393594876535182237613088666216274143349209937774495196921128430796714831648467788938993258470670900595693414282660104541415681 = (3711584534117716221648672614997023748791621435469247271086891397908769567773720102136902537152161308873426282522323937525409348689701121 : Int) * 4112226510528804385265393594876535182237613088666216274143349209937774495196921128430796714831648467788938993258470670900595693414282660104541415681 := rfl
  have hBridge19 : (q11EdgeS001G020082P07LogP5 * (q11EdgeS001G020082P07LogY ^ 2)) = q11EdgeS001G020082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P07LogY ^ 2) 5 q11EdgeS001G020082P07LogP5 q11EdgeS001G020082P07LogP6 q11EdgeS001G020082P07LogP5_exact hBridge19
def q11EdgeS001G020082P07LogPositive : QI := ⟨((135843197605 : Rat) / 274877906944), ((271686395211 : Rat) / 549755813888)⟩
theorem q11EdgeS001G020082P07LogPositive_exact : logPos q11EdgeS001G020082P07LogArgument q11EdgeS001G020082P07LogK = q11EdgeS001G020082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G020082P07LogArgument q11EdgeS001G020082P07LogK q11EdgeS001G020082P07LogDown q11EdgeS001G020082P07LogUp q11EdgeS001G020082P07LogY q11EdgeS001G020082P07LogH0 q11EdgeS001G020082P07LogP6 q11EdgeS001G020082P07LogPositive
    q11EdgeS001G020082P07LogDown_exact q11EdgeS001G020082P07LogUp_exact q11EdgeS001G020082P07LogY_exact q11EdgeS001G020082P07LogH0_exact q11EdgeS001G020082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P07LogDown = N3.frac (901147434815) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G020082P07LogUp = N3.frac (14080428669) (17179869184) := rfl
  have hBridge6 : q11EdgeS001G020082P07LogY = N3.frac (-198364192961) (2000659062591) := rfl
  have hBridge7 : q11EdgeS001G020082P07LogH0 = N3.frac (5153829973793007244167595937566622581289784060712658517058461927129824624187243045861530710580953531943116571431221043461436) (5136897043665563728080369050693761196625372512663029702909155271660353306637128673027388953411860552596299586368669194352005) := rfl
  have hBridge8 : q11EdgeS001G020082P07LogP6 = N3.frac (3711584534117716221648672614997023748791621435469247271086891397908769567773720102136902537152161308873426282522323937525409348689701121) (4112226510528804385265393594876535182237613088666216274143349209937774495196921128430796714831648467788938993258470670900595693414282660104541415681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (901147434815 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 901147434814 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G020082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2000659062591 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2000659062590 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-198364192961 : Int) * 1 < (0 : Int) * 2000659062591 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198364192960 rfl
  have hBridge16 : q11EdgeS001G020082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G020082P07LogY) = N3.frac (198364192961) (2000659062591) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-198364192961) (2000659062591))
  have hInt18 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5136897043665563728080369050693761196625372512663029702909155271660353306637128673027388953411860552596299586368669194352005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10277179624006425922728842368870308833852528203790595282484219811431668394596505029574823729601321504298523981719742752104461514981344955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-198364192961 : Int) * (5153829973793007244167595937566622581289784060712658517058461927129824624187243045861530710580953531943116571431221043461436 : Int) * (10277179624006425922728842368870308833852528203790595282484219811431668394596505029574823729601321504298523981719742752104461514981344955 : Int) = (-1022335323409661662054531842382945230508026633677227933253084851831052452650367587343882050360507710821738852851099471005028058066151996 : Int) * 2000659062591 * 5136897043665563728080369050693761196625372512663029702909155271660353306637128673027388953411860552596299586368669194352005 := rfl
  have hBridge22 : (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogH0) = N3.frac (-1022335323409661662054531842382945230508026633677227933253084851831052452650367587343882050360507710821738852851099471005028058066151996) (10277179624006425922728842368870308833852528203790595282484219811431668394596505029574823729601321504298523981719742752104461514981344955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10277179624006425922728842368870308833852528203790595282484219811431668394596505029574823729601321504298523981719742752104461514981344955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10277179624006425922728842368870308833852528203790595282484219811431668394596505029574823729601321504298523981719742752104461514981344955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1022335323409661662054531842382945230508026633677227933253084851831052452650367587343882050360507710821738852851099471005028058066151996 : Int) * (10277179624006425922728842368870308833852528203790595282484219811431668394596505029574823729601321504298523981719742752104461514981344955 : Int) = (-2044670646819323324109063684765890461016053267354455866506169703662104905300735174687764100721015421643477705702198942010056116132303992 : Int) * 1 * 10277179624006425922728842368870308833852528203790595282484219811431668394596505029574823729601321504298523981719742752104461514981344955 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogH0)) = N3.frac (-2044670646819323324109063684765890461016053267354455866506169703662104905300735174687764100721015421643477705702198942010056116132303992) (10277179624006425922728842368870308833852528203790595282484219811431668394596505029574823729601321504298523981719742752104461514981344955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4112226510528804385265393594876535182237613088666216274143349209937774495196921128430796714831648467788938993258470670900595693414282660104541415681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8227163235716416773129072362278344498077534355792304417518501701911268383001420456755719674310368169945860144690979201014252641729710378975457702758285527889471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198364192961 : Int) * (3711584534117716221648672614997023748791621435469247271086891397908769567773720102136902537152161308873426282522323937525409348689701121 : Int) * (8227163235716416773129072362278344498077534355792304417518501701911268383001420456755719674310368169945860144690979201014252641729710378975457702758285527889471 : Int) = (736245470716789948479757140150786081346000785005485575263302801452426198415950781525089163318501797291566652631467167333439608883997205679462009281 : Int) * 2000659062591 * 4112226510528804385265393594876535182237613088666216274143349209937774495196921128430796714831648467788938993258470670900595693414282660104541415681 := rfl
  have hBridge32 : ((-q11EdgeS001G020082P07LogY) * q11EdgeS001G020082P07LogP6) = N3.frac (736245470716789948479757140150786081346000785005485575263302801452426198415950781525089163318501797291566652631467167333439608883997205679462009281) (8227163235716416773129072362278344498077534355792304417518501701911268383001420456755719674310368169945860144690979201014252641729710378975457702758285527889471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2000659062591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-198364192961 : Int) * (-198364192961 : Int) * (4002636684727498855633281 : Int) = (39348353049068841947521 : Int) * 2000659062591 * 2000659062591 := rfl
  have hBridge37 : (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) = N3.frac (39348353049068841947521) (4002636684727498855633281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G020082P07LogY ^ 2) = (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogY) := pow_two q11EdgeS001G020082P07LogY
  have hBridge39 : (q11EdgeS001G020082P07LogY ^ 2) = N3.frac (39348353049068841947521) (4002636684727498855633281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4002636684727498855633281 - (39348353049068841947521 : Int) * 1) * (4002636684727498855633281 : Int) = (3963288331678430013685760 : Int) * 1 * 4002636684727498855633281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G020082P07LogY ^ 2)) = N3.frac (3963288331678430013685760) (4002636684727498855633281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8227163235716416773129072362278344498077534355792304417518501701911268383001420456755719674310368169945860144690979201014252641729710378975457702758285527889471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4002636684727498855633281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8146285217277596488306564397496240963626421633054548957179317403618219658409330950508377146831665827318614118212668635464826131747032507097433837218348306268160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3963288331678430013685760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (736245470716789948479757140150786081346000785005485575263302801452426198415950781525089163318501797291566652631467167333439608883997205679462009281 : Int) * 4002636684727498855633281 * (8146285217277596488306564397496240963626421633054548957179317403618219658409330950508377146831665827318614118212668635464826131747032507097433837218348306268160 : Int) = (736245470716789948479757140150786081346000785005485575263302801452426198415950781525089163318501797291566652631467167333439608883997205679462009281 : Int) * 8227163235716416773129072362278344498077534355792304417518501701911268383001420456755719674310368169945860144690979201014252641729710378975457702758285527889471 * (3963288331678430013685760 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G020082P07LogY) * q11EdgeS001G020082P07LogP6) / ((1 : Rat) - (q11EdgeS001G020082P07LogY ^ 2))) = N3.frac (736245470716789948479757140150786081346000785005485575263302801452426198415950781525089163318501797291566652631467167333439608883997205679462009281) (8146285217277596488306564397496240963626421633054548957179317403618219658409330950508377146831665827318614118212668635464826131747032507097433837218348306268160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8146285217277596488306564397496240963626421633054548957179317403618219658409330950508377146831665827318614118212668635464826131747032507097433837218348306268160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4073142608638798244153282198748120481813210816527274478589658701809109829204665475254188573415832913659307059106334317732413065873516253548716918609174153134080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (736245470716789948479757140150786081346000785005485575263302801452426198415950781525089163318501797291566652631467167333439608883997205679462009281 : Int) * (4073142608638798244153282198748120481813210816527274478589658701809109829204665475254188573415832913659307059106334317732413065873516253548716918609174153134080 : Int) = (736245470716789948479757140150786081346000785005485575263302801452426198415950781525089163318501797291566652631467167333439608883997205679462009281 : Int) * 1 * 8146285217277596488306564397496240963626421633054548957179317403618219658409330950508377146831665827318614118212668635464826131747032507097433837218348306268160 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G020082P07LogY) * q11EdgeS001G020082P07LogP6) / ((1 : Rat) - (q11EdgeS001G020082P07LogY ^ 2)))) = N3.frac (736245470716789948479757140150786081346000785005485575263302801452426198415950781525089163318501797291566652631467167333439608883997205679462009281) (4073142608638798244153282198748120481813210816527274478589658701809109829204665475254188573415832913659307059106334317732413065873516253548716918609174153134080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G020082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G020082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G020082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G020082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((14080428669 : Int) * 1099511627776 - (901147434815 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G020082P07LogUp - q11EdgeS001G020082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901147434815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (901147434815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (901147434815 : Int) = (1 : Int) * 1099511627776 * (901147434815 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G020082P07LogUp - q11EdgeS001G020082P07LogDown) / q11EdgeS001G020082P07LogDown) = N3.frac (1) (901147434815) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10277179624006425922728842368870308833852528203790595282484219811431668394596505029574823729601321504298523981719742752104461514981344955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4073142608638798244153282198748120481813210816527274478589658701809109829204665475254188573415832913659307059106334317732413065873516253548716918609174153134080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4073142608638798244153282198748120481813210816527274478589658701809109829204665475254188573415832913659307059106334317732413065873516253548716918609174153134080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2044670646819323324109063684765890461016053267354455866506169703662104905300735174687764100721015421643477705702198942010056116132303992 : Int) * 4073142608638798244153282198748120481813210816527274478589658701809109829204665475254188573415832913659307059106334317732413065873516253548716918609174153134080 - (736245470716789948479757140150786081346000785005485575263302801452426198415950781525089163318501797291566652631467167333439608883997205679462009281 : Int) * 10277179624006425922728842368870308833852528203790595282484219811431668394596505029574823729601321504298523981719742752104461514981344955) * (4073142608638798244153282198748120481813210816527274478589658701809109829204665475254188573415832913659307059106334317732413065873516253548716918609174153134080 : Int) = (-810361931667177478536925624684264815418522465888255223835479563952507999774174694003928813001556922189079796283032149122630003521448422319834191326819530164673 : Int) * 10277179624006425922728842368870308833852528203790595282484219811431668394596505029574823729601321504298523981719742752104461514981344955 * 4073142608638798244153282198748120481813210816527274478589658701809109829204665475254188573415832913659307059106334317732413065873516253548716918609174153134080 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P07LogY) * q11EdgeS001G020082P07LogP6) / ((1 : Rat) - (q11EdgeS001G020082P07LogY ^ 2))))) = N3.frac (-810361931667177478536925624684264815418522465888255223835479563952507999774174694003928813001556922189079796283032149122630003521448422319834191326819530164673) (4073142608638798244153282198748120481813210816527274478589658701809109829204665475254188573415832913659307059106334317732413065873516253548716918609174153134080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G020082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4073142608638798244153282198748120481813210816527274478589658701809109829204665475254188573415832913659307059106334317732413065873516253548716918609174153134080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (388445149291877579131439418673336075002022821095206687792745466404829962654558703923624856320937434545450883780129844449273401820518136362907115803639808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-810361931667177478536925624684264815418522465888255223835479563952507999774174694003928813001556922189079796283032149122630003521448422319834191326819530164673 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4073142608638798244153282198748120481813210816527274478589658701809109829204665475254188573415832913659307059106334317732413065873516253548716918609174153134080) * (388445149291877579131439418673336075002022821095206687792745466404829962654558703923624856320937434545450883780129844449273401820518136362907115803639808000000000000000000000 : Int) = (191967523911417604568547424233974489098041564137384026140549532671214214345002113723298474541762791321911502259860052135841825936437151860449180164769551800065950428571831311 : Int) * 4073142608638798244153282198748120481813210816527274478589658701809109829204665475254188573415832913659307059106334317732413065873516253548716918609174153134080 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P07LogY) * q11EdgeS001G020082P07LogP6) / ((1 : Rat) - (q11EdgeS001G020082P07LogY ^ 2))))) + ((q11EdgeS001G020082P07LogK : Rat) * L2.lo)) = N3.frac (191967523911417604568547424233974489098041564137384026140549532671214214345002113723298474541762791321911502259860052135841825936437151860449180164769551800065950428571831311) (388445149291877579131439418673336075002022821095206687792745466404829962654558703923624856320937434545450883780129844449273401820518136362907115803639808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10277179624006425922728842368870308833852528203790595282484219811431668394596505029574823729601321504298523981719742752104461514981344955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4073142608638798244153282198748120481813210816527274478589658701809109829204665475254188573415832913659307059106334317732413065873516253548716918609174153134080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1357714202879599414717760732916040160604403605509091492863219567269703276401555158418062857805277637886435686368778105910804355291172084516238972869724717711360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2044670646819323324109063684765890461016053267354455866506169703662104905300735174687764100721015421643477705702198942010056116132303992 : Int) * 4073142608638798244153282198748120481813210816527274478589658701809109829204665475254188573415832913659307059106334317732413065873516253548716918609174153134080 + (736245470716789948479757140150786081346000785005485575263302801452426198415950781525089163318501797291566652631467167333439608883997205679462009281 : Int) * 10277179624006425922728842368870308833852528203790595282484219811431668394596505029574823729601321504298523981719742752104461514981344955) * (1357714202879599414717760732916040160604403605509091492863219567269703276401555158418062857805277637886435686368778105910804355291172084516238972869724717711360 : Int) = (-270120643888568329198497348262435100379406964575187740755156197600660464723756613869032303812835581287480930896149671939122356395593847700688732305153535382037 : Int) * 10277179624006425922728842368870308833852528203790595282484219811431668394596505029574823729601321504298523981719742752104461514981344955 * 4073142608638798244153282198748120481813210816527274478589658701809109829204665475254188573415832913659307059106334317732413065873516253548716918609174153134080 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P07LogY) * q11EdgeS001G020082P07LogP6) / ((1 : Rat) - (q11EdgeS001G020082P07LogY ^ 2))))) = N3.frac (-270120643888568329198497348262435100379406964575187740755156197600660464723756613869032303812835581287480930896149671939122356395593847700688732305153535382037) (1357714202879599414717760732916040160604403605509091492863219567269703276401555158418062857805277637886435686368778105910804355291172084516238972869724717711360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1357714202879599414717760732916040160604403605509091492863219567269703276401555158418062857805277637886435686368778105910804355291172084516238972869724717711360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901147434815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1357714202879599414717760732916040160604403605509091492863219567269703276401555158418062857805277637886435686368778105910804355291172084516238972869724717711360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-270120643888568329198497348262435100379406964575187740755156197600660464723756613869032303812835581287480930896149671939122356395593847700688732305153535382037 : Int) * 901147434815 + (1 : Int) * 1357714202879599414717760732916040160604403605509091492863219567269703276401555158418062857805277637886435686368778105910804355291172084516238972869724717711360) * (1357714202879599414717760732916040160604403605509091492863219567269703276401555158418062857805277637886435686368778105910804355291172084516238972869724717711360 : Int) = (-270120643887061678732185662260703960076892203362368404006025164684329231248303197670427203022463796559464634858454740861232376766100200430031520891587426652693 : Int) * 1357714202879599414717760732916040160604403605509091492863219567269703276401555158418062857805277637886435686368778105910804355291172084516238972869724717711360 * 901147434815 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P07LogY) * q11EdgeS001G020082P07LogP6) / ((1 : Rat) - (q11EdgeS001G020082P07LogY ^ 2))))) + ((q11EdgeS001G020082P07LogUp - q11EdgeS001G020082P07LogDown) / q11EdgeS001G020082P07LogDown)) = N3.frac (-270120643887061678732185662260703960076892203362368404006025164684329231248303197670427203022463796559464634858454740861232376766100200430031520891587426652693) (1357714202879599414717760732916040160604403605509091492863219567269703276401555158418062857805277637886435686368778105910804355291172084516238972869724717711360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G020082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1357714202879599414717760732916040160604403605509091492863219567269703276401555158418062857805277637886435686368778105910804355291172084516238972869724717711360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (129481716430625859710479806224445358334007607031735562597581822134943320884852901307874952106979144848483627926709948149757800606839378787635705267879936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-270120643887061678732185662260703960076892203362368404006025164684329231248303197670427203022463796559464634858454740861232376766100200430031520891587426652693 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1357714202879599414717760732916040160604403605509091492863219567269703276401555158418062857805277637886435686368778105910804355291172084516238972869724717711360) * (129481716430625859710479806224445358334007607031735562597581822134943320884852901307874952106979144848483627926709948149757800606839378787635705267879936000000000000000000000 : Int) = (63989174637329696134730454115754193377071363117507745686936249682698527676839959579775191185455475003483671640314544033575597286653817012777189799069237452926707499329584123 : Int) * 1357714202879599414717760732916040160604403605509091492863219567269703276401555158418062857805277637886435686368778105910804355291172084516238972869724717711360 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P07LogY) * q11EdgeS001G020082P07LogP6) / ((1 : Rat) - (q11EdgeS001G020082P07LogY ^ 2))))) + ((q11EdgeS001G020082P07LogUp - q11EdgeS001G020082P07LogDown) / q11EdgeS001G020082P07LogDown)) + ((q11EdgeS001G020082P07LogK : Rat) * L2.hi)) = N3.frac (63989174637329696134730454115754193377071363117507745686936249682698527676839959579775191185455475003483671640314544033575597286653817012777189799069237452926707499329584123) (129481716430625859710479806224445358334007607031735562597581822134943320884852901307874952106979144848483627926709948149757800606839378787635705267879936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (388445149291877579131439418673336075002022821095206687792745466404829962654558703923624856320937434545450883780129844449273401820518136362907115803639808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (543372790420 : Int) * 388445149291877579131439418673336075002022821095206687792745466404829962654558703923624856320937434545450883780129844449273401820518136362907115803639808000000000000000000000 ≤ (191967523911417604568547424233974489098041564137384026140549532671214214345002113723298474541762791321911502259860052135841825936437151860449180164769551800065950428571831311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129965617181675715636042865946098795377317443626296913286012059630290225385933058931953499626571628891957141513435018735220586272875579992618522059424699871539063698894094336 rfl
  have hInt115 : (191967523911417604568547424233974489098041564137384026140549532671214214345002113723298474541762791321911502259860052135841825936437151860449180164769551800065950428571831311 : Int) * 1099511627776 < ((543372790420 : Int)+1) * 388445149291877579131439418673336075002022821095206687792745466404829962654558703923624856320937434545450883780129844449273401820518136362907115803639808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258479532110201863495396552727237279624705377468909774506733406774539737268625644991671356694365805653493742266694825714052815547642556370288593744215108128460936301105905663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P07LogY) * q11EdgeS001G020082P07LogP6) / ((1 : Rat) - (q11EdgeS001G020082P07LogY ^ 2))))) + ((q11EdgeS001G020082P07LogK : Rat) * L2.lo))) = N3.frac (543372790420) 1099511627776 := root129_rdn_cert (543372790420 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (129481716430625859710479806224445358334007607031735562597581822134943320884852901307874952106979144848483627926709948149757800606839378787635705267879936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((543372790422 : Int)-1) * 129481716430625859710479806224445358334007607031735562597581822134943320884852901307874952106979144848483627926709948149757800606839378787635705267879936000000000000000000000 < (63989174637329696134730454115754193377071363117507745686936249682698527676839959579775191185455475003483671640314544033575597286653817012777189799069237452926707499329584123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123291196755445526864332904930651844371137673303165386634765790361963837622932240360765171878714918809424890969811659150146834738480601757269514475615281812097467792855400447 rfl
  have hInt119 : (63989174637329696134730454115754193377071363117507745686936249682698527676839959579775191185455475003483671640314544033575597286653817012777189799069237452926707499329584123 : Int) * 1099511627776 ≤ (543372790422 : Int) * 129481716430625859710479806224445358334007607031735562597581822134943320884852901307874952106979144848483627926709948149757800606839378787635705267879936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6190519675180332846146901293793513962869933728570175962816031772979483261920660947109780228264226039058736956898288999610965868358777030366190792264654187902532207144599552 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P07LogY) * q11EdgeS001G020082P07LogP6) / ((1 : Rat) - (q11EdgeS001G020082P07LogY ^ 2))))) + ((q11EdgeS001G020082P07LogUp - q11EdgeS001G020082P07LogDown) / q11EdgeS001G020082P07LogDown)) + ((q11EdgeS001G020082P07LogK : Rat) * L2.hi))) = N3.frac (543372790422) 1099511627776 := root129_rup_cert (543372790422 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G020082P07LogPositive.lo = N3.frac (135843197605) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G020082P07LogPositive.hi = N3.frac (271686395211) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (543372790420 : Int) * 274877906944 = (135843197605 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P07LogY) * q11EdgeS001G020082P07LogP6) / ((1 : Rat) - (q11EdgeS001G020082P07LogY ^ 2))))) + ((q11EdgeS001G020082P07LogK : Rat) * L2.lo))) = q11EdgeS001G020082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (543372790422 : Int) * 549755813888 = (271686395211 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G020082P07LogY * q11EdgeS001G020082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P07LogY) * q11EdgeS001G020082P07LogP6) / ((1 : Rat) - (q11EdgeS001G020082P07LogY ^ 2))))) + ((q11EdgeS001G020082P07LogUp - q11EdgeS001G020082P07LogDown) / q11EdgeS001G020082P07LogDown)) + ((q11EdgeS001G020082P07LogK : Rat) * L2.hi))) = q11EdgeS001G020082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G020082P07LogValue : QI := ⟨((135843197605 : Rat) / 274877906944), ((271686395211 : Rat) / 549755813888)⟩
theorem q11EdgeS001G020082P07LogValue_exact : logI q11EdgeS001G020082P07LogArgument = q11EdgeS001G020082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G020082P07LogArgument q11EdgeS001G020082P07LogK q11EdgeS001G020082P07LogPositive q11EdgeS001G020082P07LogValue q11EdgeS001G020082P07LogK_exact q11EdgeS001G020082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P07LogArgument = N3.frac (643068147688552800676588844287933713611929) (392311445673992837809407594948531281640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (392311445673992837809407594948531281640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392311445673992837809407594948531281640624 rfl
  have hInt7 : (0 : Int) * 392311445673992837809407594948531281640625 < (643068147688552800676588844287933713611929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643068147688552800676588844287933713611928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G020082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082P07LogPositive.lo = N3.frac (135843197605) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G020082P07LogPositive.hi = N3.frac (271686395211) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G020082P07LogValue.lo = N3.frac (135843197605) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G020082P07LogValue.hi = N3.frac (271686395211) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (135843197605 : Int) * 274877906944 = (135843197605 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G020082P07LogPositive.lo = q11EdgeS001G020082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (271686395211 : Int) * 549755813888 = (271686395211 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G020082P07LogPositive.hi = q11EdgeS001G020082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G020082P07AtanMagnitude : Rat := ((799156408502634032827 : Rat) / 66461887106250000000)
def q11EdgeS001G020082P07AtanReduced : Rat := ((66461887106250000000 : Rat) / 799156408502634032827)
def q11EdgeS001G020082P07AtanRatio : Rat := ((66461887106250000000 : Rat) / 799156408502634032827)
def q11EdgeS001G020082P07AtanDown : Rat := ((91440945601 : Rat) / 1099511627776)
def q11EdgeS001G020082P07AtanUp : Rat := ((45720472801 : Rat) / 549755813888)
def q11EdgeS001G020082P07AtanIndex : Nat := 0
theorem q11EdgeS001G020082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G020082P07AtanArgument = q11EdgeS001G020082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G020082P07AtanArgument = N3.frac (799156408502634032827) (66461887106250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (66461887106250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66461887106249999999 rfl
  have hInt5 : (0 : Int) * 66461887106250000000 ≤ (799156408502634032827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799156408502634032827 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G020082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G020082P07AtanMagnitude = N3.frac (799156408502634032827) (66461887106250000000) := rfl
  have hInt8 : (66461887106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66461887106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (799156408502634032827 : Int) * 66461887106250000000 = (799156408502634032827 : Int) * 66461887106250000000 := rfl
  have hBridge11 : q11EdgeS001G020082P07AtanArgument = q11EdgeS001G020082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G020082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G020082P07AtanMagnitude = q11EdgeS001G020082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G020082P07AtanMagnitude = N3.frac (799156408502634032827) (66461887106250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (66461887106250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66461887106249999999 rfl
  have hInt5 : (1 : Int) * 66461887106250000000 < (799156408502634032827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732694521396384032826 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G020082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (66461887106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (799156408502634032827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (799156408502634032827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 66461887106250000000 * (799156408502634032827 : Int) = (66461887106250000000 : Int) * 1 * (799156408502634032827 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G020082P07AtanMagnitude) = N3.frac (66461887106250000000) (799156408502634032827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G020082P07AtanReduced = N3.frac (66461887106250000000) (799156408502634032827) := rfl
  have hInt14 : (799156408502634032827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (799156408502634032827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (66461887106250000000 : Int) * 799156408502634032827 = (66461887106250000000 : Int) * 799156408502634032827 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G020082P07AtanMagnitude) = q11EdgeS001G020082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G020082P07AtanIndex_exact : atIdx q11EdgeS001G020082P07AtanReduced = q11EdgeS001G020082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G020082P07AtanReduced = N3.frac (66461887106250000000) (799156408502634032827) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (799156408502634032827 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 799156408502634032826 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (66461887106250000000 : Int) * 8 < (1 : Int) * 799156408502634032827 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267461311652634032826 rfl
  have hBridge13 : q11EdgeS001G020082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G020082P07AtanIndex]
theorem q11EdgeS001G020082P07AtanRatio_exact : (q11EdgeS001G020082P07AtanReduced - (q11EdgeS001G020082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G020082P07AtanReduced * ((q11EdgeS001G020082P07AtanIndex : Rat) / 4)) = q11EdgeS001G020082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G020082P07AtanReduced = N3.frac (66461887106250000000) (799156408502634032827) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G020082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G020082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G020082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G020082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (799156408502634032827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (799156408502634032827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((66461887106250000000 : Int) * 1 - (0 : Int) * 799156408502634032827) * (799156408502634032827 : Int) = (66461887106250000000 : Int) * 799156408502634032827 * 1 := rfl
  have hBridge16 : (q11EdgeS001G020082P07AtanReduced - ((q11EdgeS001G020082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (66461887106250000000) (799156408502634032827) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (799156408502634032827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66461887106250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 799156408502634032827 * 1 := rfl
  have hBridge22 : (q11EdgeS001G020082P07AtanReduced * ((q11EdgeS001G020082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G020082P07AtanReduced * ((q11EdgeS001G020082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (799156408502634032827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (799156408502634032827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (66461887106250000000 : Int) * 1 * (799156408502634032827 : Int) = (66461887106250000000 : Int) * 799156408502634032827 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082P07AtanReduced - ((q11EdgeS001G020082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082P07AtanReduced * ((q11EdgeS001G020082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (66461887106250000000) (799156408502634032827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G020082P07AtanRatio = N3.frac (66461887106250000000) (799156408502634032827) := rfl
  have hInt35 : (799156408502634032827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (799156408502634032827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (66461887106250000000 : Int) * 799156408502634032827 = (66461887106250000000 : Int) * 799156408502634032827 := rfl
  have hBridge38 : ((q11EdgeS001G020082P07AtanReduced - ((q11EdgeS001G020082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082P07AtanReduced * ((q11EdgeS001G020082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G020082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G020082P07AtanDown_exact : rdn q11EdgeS001G020082P07AtanRatio = q11EdgeS001G020082P07AtanDown := by
  have hBridge1 : q11EdgeS001G020082P07AtanRatio = N3.frac (66461887106250000000) (799156408502634032827) := rfl
  have hInt2 : 0 < (799156408502634032827 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (91440945601 : Int) * 799156408502634032827 ≤ (66461887106250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 677791302255044755973 rfl
  have hInt4 : (66461887106250000000 : Int) * 1099511627776 < ((91440945601 : Int)+1) * 799156408502634032827 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121365106247589276853 rfl
  have hBridge5 : (rdn q11EdgeS001G020082P07AtanRatio) = N3.frac (91440945601) 1099511627776 := root129_rdn_cert (91440945601 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082P07AtanDown = N3.frac (91440945601) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91440945601 : Int) * 1099511627776 = (91440945601 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G020082P07AtanRatio) = q11EdgeS001G020082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G020082P07AtanUp_exact : rup q11EdgeS001G020082P07AtanRatio = q11EdgeS001G020082P07AtanUp := by
  have hBridge1 : q11EdgeS001G020082P07AtanRatio = N3.frac (66461887106250000000) (799156408502634032827) := rfl
  have hInt2 : 0 < (799156408502634032827 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((91440945602 : Int)-1) * 799156408502634032827 < (66461887106250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 677791302255044755972 rfl
  have hInt4 : (66461887106250000000 : Int) * 1099511627776 ≤ (91440945602 : Int) * 799156408502634032827 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121365106247589276854 rfl
  have hBridge5 : (rup q11EdgeS001G020082P07AtanRatio) = N3.frac (91440945602) 1099511627776 := root129_rup_cert (91440945602 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082P07AtanUp = N3.frac (45720472801) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91440945602 : Int) * 549755813888 = (45720472801 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G020082P07AtanRatio) = q11EdgeS001G020082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G020082P07AtanH0 : Rat := ((8926952778802679374410774965917673014316746474943694226996531055932919981813477139135401837626695949881168872821856885814853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G020082P07AtanH1 : Rat := ((2456877370302336588913833654965435909636611920431001339591388568439945308620161202017214705650678587 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G020082P07AtanH2 : Rat := ((1218408339613484789555745358499811005257635622352745719334557857480228705093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G020082P07AtanH3 : Rat := ((143914722282029509713619518531688460384406287087935 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G020082P07AtanH4 : Rat := ((13222930996969275550507127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G020082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082P07AtanP1 : Rat := ((8361446532405041251201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G020082P07AtanP2 : Rat := ((69913788114268288554507142985038471583942401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G020082P07AtanP3 : Rat := ((584580401195349369265663873638192536994687528282684046401356073601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G020082P07AtanP4 : Rat := ((4887937768486801815302519447459441881148829600947369152179994242685185007206469685644801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G020082P07AtanP5 : Rat := ((40870230304925604355873073840547357113114044962941986788883661036628221991103114738262926188495779345500656001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G020082P07AtanP6 : Rat := ((341734245461715626278999101637748545616334126867672824010297297733124822045136741308191020966764291757773530361495637108411329107201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G020082P07AtanH6_exact : hsum (-q11EdgeS001G020082P07AtanDown ^ 2) 6 0 = q11EdgeS001G020082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G020082P07AtanDown = N3.frac (91440945601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91440945601 : Int) * (91440945601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8361446532405041251201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P07AtanDown ^ 2) = (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) := pow_two q11EdgeS001G020082P07AtanDown
  have hBridge8 : (q11EdgeS001G020082P07AtanDown ^ 2) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P07AtanDown ^ 2)) = N3.frac (-8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G020082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G020082P07AtanH5_exact : hsum (-q11EdgeS001G020082P07AtanDown ^ 2) 5 1 = q11EdgeS001G020082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G020082P07AtanDown = N3.frac (91440945601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91440945601 : Int) * (91440945601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8361446532405041251201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P07AtanDown ^ 2) = (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) := pow_two q11EdgeS001G020082P07AtanDown
  have hBridge8 : (q11EdgeS001G020082P07AtanDown ^ 2) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P07AtanDown ^ 2)) = N3.frac (-8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8361446532405041251201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P07AtanDown ^ 2)) * q11EdgeS001G020082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082P07AtanDown ^ 2)) * q11EdgeS001G020082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082P07AtanDown ^ 2)) * q11EdgeS001G020082P07AtanH6)) = q11EdgeS001G020082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P07AtanDown ^ 2) 5 0 q11EdgeS001G020082P07AtanH6 q11EdgeS001G020082P07AtanH5 q11EdgeS001G020082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_205f9f72f4e929f4 : q11EdgeS001G020082P07AtanH4 = N3.frac (13222930996969275550507127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G020082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P07AtanH4_exact : hsum (-q11EdgeS001G020082P07AtanDown ^ 2) 4 2 = q11EdgeS001G020082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G020082P07AtanDown = N3.frac (91440945601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91440945601 : Int) * (91440945601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8361446532405041251201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P07AtanDown ^ 2) = (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) := pow_two q11EdgeS001G020082P07AtanDown
  have hBridge8 : (q11EdgeS001G020082P07AtanDown ^ 2) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P07AtanDown ^ 2)) = N3.frac (-8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P07AtanH4 = N3.frac (13222930996969275550507127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_205f9f72f4e929f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8361446532405041251201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8361446532405041251201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P07AtanDown ^ 2)) * q11EdgeS001G020082P07AtanH5) = N3.frac (-8361446532405041251201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8361446532405041251201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13222930996969275550507127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082P07AtanDown ^ 2)) * q11EdgeS001G020082P07AtanH5)) = N3.frac (13222930996969275550507127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13222930996969275550507127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13222930996969275550507127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082P07AtanDown ^ 2)) * q11EdgeS001G020082P07AtanH5)) = q11EdgeS001G020082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P07AtanDown ^ 2) 4 1 q11EdgeS001G020082P07AtanH5 q11EdgeS001G020082P07AtanH4 q11EdgeS001G020082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_962500098f72fd91 : q11EdgeS001G020082P07AtanH3 = N3.frac (143914722282029509713619518531688460384406287087935) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G020082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P07AtanH3_exact : hsum (-q11EdgeS001G020082P07AtanDown ^ 2) 3 3 = q11EdgeS001G020082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G020082P07AtanDown = N3.frac (91440945601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91440945601 : Int) * (91440945601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8361446532405041251201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P07AtanDown ^ 2) = (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) := pow_two q11EdgeS001G020082P07AtanDown
  have hBridge8 : (q11EdgeS001G020082P07AtanDown ^ 2) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P07AtanDown ^ 2)) = N3.frac (-8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P07AtanH3 = N3.frac (143914722282029509713619518531688460384406287087935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_962500098f72fd91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P07AtanH4 = N3.frac (13222930996969275550507127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_205f9f72f4e929f4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8361446532405041251201 : Int) * (13222930996969275550507127 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-110562830532839884077897129603365508790147809527 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P07AtanDown ^ 2)) * q11EdgeS001G020082P07AtanH4) = N3.frac (-110562830532839884077897129603365508790147809527) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-110562830532839884077897129603365508790147809527 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143914722282029509713619518531688460384406287087935 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082P07AtanDown ^ 2)) * q11EdgeS001G020082P07AtanH4)) = N3.frac (143914722282029509713619518531688460384406287087935) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143914722282029509713619518531688460384406287087935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143914722282029509713619518531688460384406287087935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082P07AtanDown ^ 2)) * q11EdgeS001G020082P07AtanH4)) = q11EdgeS001G020082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P07AtanDown ^ 2) 3 2 q11EdgeS001G020082P07AtanH4 q11EdgeS001G020082P07AtanH3 q11EdgeS001G020082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cff2789d77a63ed3 : q11EdgeS001G020082P07AtanH2 = N3.frac (1218408339613484789555745358499811005257635622352745719334557857480228705093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G020082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P07AtanH2_exact : hsum (-q11EdgeS001G020082P07AtanDown ^ 2) 2 4 = q11EdgeS001G020082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G020082P07AtanDown = N3.frac (91440945601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91440945601 : Int) * (91440945601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8361446532405041251201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P07AtanDown ^ 2) = (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) := pow_two q11EdgeS001G020082P07AtanDown
  have hBridge8 : (q11EdgeS001G020082P07AtanDown ^ 2) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P07AtanDown ^ 2)) = N3.frac (-8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P07AtanH2 = N3.frac (1218408339613484789555745358499811005257635622352745719334557857480228705093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cff2789d77a63ed3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P07AtanH3 = N3.frac (143914722282029509713619518531688460384406287087935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_962500098f72fd91
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8361446532405041251201 : Int) * (143914722282029509713619518531688460384406287087935 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1203335255587110169095961903006305242162143636411643728743048003111359935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P07AtanDown ^ 2)) * q11EdgeS001G020082P07AtanH3) = N3.frac (-1203335255587110169095961903006305242162143636411643728743048003111359935) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1203335255587110169095961903006305242162143636411643728743048003111359935 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218408339613484789555745358499811005257635622352745719334557857480228705093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082P07AtanDown ^ 2)) * q11EdgeS001G020082P07AtanH3)) = N3.frac (1218408339613484789555745358499811005257635622352745719334557857480228705093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218408339613484789555745358499811005257635622352745719334557857480228705093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218408339613484789555745358499811005257635622352745719334557857480228705093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082P07AtanDown ^ 2)) * q11EdgeS001G020082P07AtanH3)) = q11EdgeS001G020082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P07AtanDown ^ 2) 2 3 q11EdgeS001G020082P07AtanH3 q11EdgeS001G020082P07AtanH2 q11EdgeS001G020082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_017f0a8b04d0a7cc : q11EdgeS001G020082P07AtanH1 = N3.frac (2456877370302336588913833654965435909636611920431001339591388568439945308620161202017214705650678587) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G020082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P07AtanH1_exact : hsum (-q11EdgeS001G020082P07AtanDown ^ 2) 1 5 = q11EdgeS001G020082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G020082P07AtanDown = N3.frac (91440945601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91440945601 : Int) * (91440945601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8361446532405041251201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P07AtanDown ^ 2) = (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) := pow_two q11EdgeS001G020082P07AtanDown
  have hBridge8 : (q11EdgeS001G020082P07AtanDown ^ 2) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P07AtanDown ^ 2)) = N3.frac (-8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P07AtanH1 = N3.frac (2456877370302336588913833654965435909636611920431001339591388568439945308620161202017214705650678587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_017f0a8b04d0a7cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P07AtanH2 = N3.frac (1218408339613484789555745358499811005257635622352745719334557857480228705093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cff2789d77a63ed3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8361446532405041251201 : Int) * (1218408339613484789555745358499811005257635622352745719334557857480228705093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10187656186314556252416415660396782729511802890932609697444488594718474656478633259306504761066693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P07AtanDown ^ 2)) * q11EdgeS001G020082P07AtanH2) = N3.frac (-10187656186314556252416415660396782729511802890932609697444488594718474656478633259306504761066693) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10187656186314556252416415660396782729511802890932609697444488594718474656478633259306504761066693 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456877370302336588913833654965435909636611920431001339591388568439945308620161202017214705650678587 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082P07AtanDown ^ 2)) * q11EdgeS001G020082P07AtanH2)) = N3.frac (2456877370302336588913833654965435909636611920431001339591388568439945308620161202017214705650678587) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456877370302336588913833654965435909636611920431001339591388568439945308620161202017214705650678587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456877370302336588913833654965435909636611920431001339591388568439945308620161202017214705650678587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082P07AtanDown ^ 2)) * q11EdgeS001G020082P07AtanH2)) = q11EdgeS001G020082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P07AtanDown ^ 2) 1 4 q11EdgeS001G020082P07AtanH2 q11EdgeS001G020082P07AtanH1 q11EdgeS001G020082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e3b2e08328655888 : q11EdgeS001G020082P07AtanH0 = N3.frac (8926952778802679374410774965917673014316746474943694226996531055932919981813477139135401837626695949881168872821856885814853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G020082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P07AtanH0_exact : hsum (-q11EdgeS001G020082P07AtanDown ^ 2) 0 6 = q11EdgeS001G020082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G020082P07AtanDown = N3.frac (91440945601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91440945601 : Int) * (91440945601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8361446532405041251201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P07AtanDown ^ 2) = (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) := pow_two q11EdgeS001G020082P07AtanDown
  have hBridge8 : (q11EdgeS001G020082P07AtanDown ^ 2) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P07AtanDown ^ 2)) = N3.frac (-8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P07AtanH0 = N3.frac (8926952778802679374410774965917673014316746474943694226996531055932919981813477139135401837626695949881168872821856885814853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e3b2e08328655888
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P07AtanH1 = N3.frac (2456877370302336588913833654965435909636611920431001339591388568439945308620161202017214705650678587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_017f0a8b04d0a7cc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8361446532405041251201 : Int) * (2456877370302336588913833654965435909636611920431001339591388568439945308620161202017214705650678587 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-20543048768458888746984965072763130235684097209565244961703614480424028474877600256319311488981636044235618063713178732987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P07AtanDown ^ 2)) * q11EdgeS001G020082P07AtanH1) = N3.frac (-20543048768458888746984965072763130235684097209565244961703614480424028474877600256319311488981636044235618063713178732987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-20543048768458888746984965072763130235684097209565244961703614480424028474877600256319311488981636044235618063713178732987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8926952778802679374410774965917673014316746474943694226996531055932919981813477139135401837626695949881168872821856885814853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082P07AtanDown ^ 2)) * q11EdgeS001G020082P07AtanH1)) = N3.frac (8926952778802679374410774965917673014316746474943694226996531055932919981813477139135401837626695949881168872821856885814853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8926952778802679374410774965917673014316746474943694226996531055932919981813477139135401837626695949881168872821856885814853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8926952778802679374410774965917673014316746474943694226996531055932919981813477139135401837626695949881168872821856885814853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082P07AtanDown ^ 2)) * q11EdgeS001G020082P07AtanH1)) = q11EdgeS001G020082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P07AtanDown ^ 2) 0 5 q11EdgeS001G020082P07AtanH1 q11EdgeS001G020082P07AtanH0 q11EdgeS001G020082P07AtanH1_exact hBridge33
theorem q11EdgeS001G020082P07AtanP0_exact : (q11EdgeS001G020082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G020082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G020082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a309a7c4a284a86f : q11EdgeS001G020082P07AtanP1 = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G020082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P07AtanP1_exact : (q11EdgeS001G020082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G020082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G020082P07AtanP1 = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a309a7c4a284a86f
  have hBridge2 : q11EdgeS001G020082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082P07AtanDown = N3.frac (91440945601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91440945601 : Int) * (91440945601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8361446532405041251201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P07AtanDown ^ 2) = (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) := pow_two q11EdgeS001G020082P07AtanDown
  have hBridge10 : (q11EdgeS001G020082P07AtanDown ^ 2) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8361446532405041251201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8361446532405041251201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P07AtanP0 * (q11EdgeS001G020082P07AtanDown ^ 2)) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8361446532405041251201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8361446532405041251201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P07AtanP0 * (q11EdgeS001G020082P07AtanDown ^ 2)) = q11EdgeS001G020082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P07AtanDown ^ 2) 0 q11EdgeS001G020082P07AtanP0 q11EdgeS001G020082P07AtanP1 q11EdgeS001G020082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ea2f2a72538483d2 : q11EdgeS001G020082P07AtanP2 = N3.frac (69913788114268288554507142985038471583942401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G020082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P07AtanP2_exact : (q11EdgeS001G020082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G020082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G020082P07AtanP2 = N3.frac (69913788114268288554507142985038471583942401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ea2f2a72538483d2
  have hBridge2 : q11EdgeS001G020082P07AtanP1 = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a309a7c4a284a86f
  have hBridge3 : q11EdgeS001G020082P07AtanDown = N3.frac (91440945601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91440945601 : Int) * (91440945601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8361446532405041251201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P07AtanDown ^ 2) = (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) := pow_two q11EdgeS001G020082P07AtanDown
  have hBridge10 : (q11EdgeS001G020082P07AtanDown ^ 2) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8361446532405041251201 : Int) * (8361446532405041251201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (69913788114268288554507142985038471583942401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P07AtanP1 * (q11EdgeS001G020082P07AtanDown ^ 2)) = N3.frac (69913788114268288554507142985038471583942401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69913788114268288554507142985038471583942401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (69913788114268288554507142985038471583942401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P07AtanP1 * (q11EdgeS001G020082P07AtanDown ^ 2)) = q11EdgeS001G020082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P07AtanDown ^ 2) 1 q11EdgeS001G020082P07AtanP1 q11EdgeS001G020082P07AtanP2 q11EdgeS001G020082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_95b9db5880503208 : q11EdgeS001G020082P07AtanP3 = N3.frac (584580401195349369265663873638192536994687528282684046401356073601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G020082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P07AtanP3_exact : (q11EdgeS001G020082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G020082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G020082P07AtanP3 = N3.frac (584580401195349369265663873638192536994687528282684046401356073601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_95b9db5880503208
  have hBridge2 : q11EdgeS001G020082P07AtanP2 = N3.frac (69913788114268288554507142985038471583942401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ea2f2a72538483d2
  have hBridge3 : q11EdgeS001G020082P07AtanDown = N3.frac (91440945601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91440945601 : Int) * (91440945601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8361446532405041251201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P07AtanDown ^ 2) = (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) := pow_two q11EdgeS001G020082P07AtanDown
  have hBridge10 : (q11EdgeS001G020082P07AtanDown ^ 2) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69913788114268288554507142985038471583942401 : Int) * (8361446532405041251201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (584580401195349369265663873638192536994687528282684046401356073601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P07AtanP2 * (q11EdgeS001G020082P07AtanDown ^ 2)) = N3.frac (584580401195349369265663873638192536994687528282684046401356073601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (584580401195349369265663873638192536994687528282684046401356073601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (584580401195349369265663873638192536994687528282684046401356073601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P07AtanP2 * (q11EdgeS001G020082P07AtanDown ^ 2)) = q11EdgeS001G020082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P07AtanDown ^ 2) 2 q11EdgeS001G020082P07AtanP2 q11EdgeS001G020082P07AtanP3 q11EdgeS001G020082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a2b0e7d4aa8fdf9f : q11EdgeS001G020082P07AtanP4 = N3.frac (4887937768486801815302519447459441881148829600947369152179994242685185007206469685644801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G020082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P07AtanP4_exact : (q11EdgeS001G020082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G020082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G020082P07AtanP4 = N3.frac (4887937768486801815302519447459441881148829600947369152179994242685185007206469685644801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a2b0e7d4aa8fdf9f
  have hBridge2 : q11EdgeS001G020082P07AtanP3 = N3.frac (584580401195349369265663873638192536994687528282684046401356073601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_95b9db5880503208
  have hBridge3 : q11EdgeS001G020082P07AtanDown = N3.frac (91440945601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91440945601 : Int) * (91440945601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8361446532405041251201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P07AtanDown ^ 2) = (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) := pow_two q11EdgeS001G020082P07AtanDown
  have hBridge10 : (q11EdgeS001G020082P07AtanDown ^ 2) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (584580401195349369265663873638192536994687528282684046401356073601 : Int) * (8361446532405041251201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4887937768486801815302519447459441881148829600947369152179994242685185007206469685644801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P07AtanP3 * (q11EdgeS001G020082P07AtanDown ^ 2)) = N3.frac (4887937768486801815302519447459441881148829600947369152179994242685185007206469685644801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4887937768486801815302519447459441881148829600947369152179994242685185007206469685644801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4887937768486801815302519447459441881148829600947369152179994242685185007206469685644801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P07AtanP3 * (q11EdgeS001G020082P07AtanDown ^ 2)) = q11EdgeS001G020082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P07AtanDown ^ 2) 3 q11EdgeS001G020082P07AtanP3 q11EdgeS001G020082P07AtanP4 q11EdgeS001G020082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4cee116341fffd1d : q11EdgeS001G020082P07AtanP5 = N3.frac (40870230304925604355873073840547357113114044962941986788883661036628221991103114738262926188495779345500656001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G020082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P07AtanP5_exact : (q11EdgeS001G020082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G020082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G020082P07AtanP5 = N3.frac (40870230304925604355873073840547357113114044962941986788883661036628221991103114738262926188495779345500656001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4cee116341fffd1d
  have hBridge2 : q11EdgeS001G020082P07AtanP4 = N3.frac (4887937768486801815302519447459441881148829600947369152179994242685185007206469685644801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a2b0e7d4aa8fdf9f
  have hBridge3 : q11EdgeS001G020082P07AtanDown = N3.frac (91440945601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91440945601 : Int) * (91440945601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8361446532405041251201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P07AtanDown ^ 2) = (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) := pow_two q11EdgeS001G020082P07AtanDown
  have hBridge10 : (q11EdgeS001G020082P07AtanDown ^ 2) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4887937768486801815302519447459441881148829600947369152179994242685185007206469685644801 : Int) * (8361446532405041251201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (40870230304925604355873073840547357113114044962941986788883661036628221991103114738262926188495779345500656001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P07AtanP4 * (q11EdgeS001G020082P07AtanDown ^ 2)) = N3.frac (40870230304925604355873073840547357113114044962941986788883661036628221991103114738262926188495779345500656001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40870230304925604355873073840547357113114044962941986788883661036628221991103114738262926188495779345500656001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (40870230304925604355873073840547357113114044962941986788883661036628221991103114738262926188495779345500656001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P07AtanP4 * (q11EdgeS001G020082P07AtanDown ^ 2)) = q11EdgeS001G020082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P07AtanDown ^ 2) 4 q11EdgeS001G020082P07AtanP4 q11EdgeS001G020082P07AtanP5 q11EdgeS001G020082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4876a3cf48f08768 : q11EdgeS001G020082P07AtanP6 = N3.frac (341734245461715626278999101637748545616334126867672824010297297733124822045136741308191020966764291757773530361495637108411329107201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G020082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P07AtanP6_exact : (q11EdgeS001G020082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G020082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G020082P07AtanP6 = N3.frac (341734245461715626278999101637748545616334126867672824010297297733124822045136741308191020966764291757773530361495637108411329107201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4876a3cf48f08768
  have hBridge2 : q11EdgeS001G020082P07AtanP5 = N3.frac (40870230304925604355873073840547357113114044962941986788883661036628221991103114738262926188495779345500656001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4cee116341fffd1d
  have hBridge3 : q11EdgeS001G020082P07AtanDown = N3.frac (91440945601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91440945601 : Int) * (91440945601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8361446532405041251201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P07AtanDown ^ 2) = (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanDown) := pow_two q11EdgeS001G020082P07AtanDown
  have hBridge10 : (q11EdgeS001G020082P07AtanDown ^ 2) = N3.frac (8361446532405041251201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40870230304925604355873073840547357113114044962941986788883661036628221991103114738262926188495779345500656001 : Int) * (8361446532405041251201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (341734245461715626278999101637748545616334126867672824010297297733124822045136741308191020966764291757773530361495637108411329107201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P07AtanP5 * (q11EdgeS001G020082P07AtanDown ^ 2)) = N3.frac (341734245461715626278999101637748545616334126867672824010297297733124822045136741308191020966764291757773530361495637108411329107201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (341734245461715626278999101637748545616334126867672824010297297733124822045136741308191020966764291757773530361495637108411329107201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (341734245461715626278999101637748545616334126867672824010297297733124822045136741308191020966764291757773530361495637108411329107201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P07AtanP5 * (q11EdgeS001G020082P07AtanDown ^ 2)) = q11EdgeS001G020082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P07AtanDown ^ 2) 5 q11EdgeS001G020082P07AtanP5 q11EdgeS001G020082P07AtanP6 q11EdgeS001G020082P07AtanP5_exact hBridge19
def q11EdgeS001G020082P07AtanSeries : QI := ⟨((12828827082669467476513138878884683339737498205215395936288215409656313943717302556080789915203012815855835093606765221726005115982849638310889544018734072540599 : Rat) / (45045 * 2 ^ 520)), ((12828827082810303192084789145138862604501639367134782532750628825800119405041757780190482076590828985392066983557798696042435413594990647880944140894906837029449 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G020082P07AtanShifted : QI := ⟨((12828827082669467476513138878884683339737498205215395936288215409656313943717302556080789915203012815855835093606765221726005115982849638310889544018734072540599 : Rat) / (45045 * 2 ^ 520)), ((12828827082810303192084789145138862604501639367134782532750628825800119405041757780190482076590828985392066983557798696042435413594990647880944140894906837029449 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G020082P07AtanPositive : QI := ⟨((4387584137722237340857478454097500189194311715238190759484992286375628331100883854306540180693869434534699810245846736282359498685914035203076330321647159570170200956927249307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4387584137724923568967691014613011464510407839232177651997164369255289766070593045445899161695307283802771626451539438106334319366126325922981420591685589880232485288457499749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G020082P07AtanValue : QI := ⟨((1635877824883 : Rat) / 1099511627776), ((1635877824885 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1da64b5baf1236bd : q11EdgeS001G020082P07AtanSeries.lo = N3.frac (12828827082669467476513138878884683339737498205215395936288215409656313943717302556080789915203012815855835093606765221726005115982849638310889544018734072540599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ca28caa6a21622f : q11EdgeS001G020082P07AtanSeries.hi = N3.frac (12828827082810303192084789145138862604501639367134782532750628825800119405041757780190482076590828985392066983557798696042435413594990647880944140894906837029449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P07AtanSeries_exact : atser q11EdgeS001G020082P07AtanRatio = q11EdgeS001G020082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G020082P07AtanRatio q11EdgeS001G020082P07AtanDown q11EdgeS001G020082P07AtanUp q11EdgeS001G020082P07AtanH0 q11EdgeS001G020082P07AtanP6 q11EdgeS001G020082P07AtanSeries
    q11EdgeS001G020082P07AtanDown_exact q11EdgeS001G020082P07AtanUp_exact q11EdgeS001G020082P07AtanH0_exact q11EdgeS001G020082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P07AtanDown = N3.frac (91440945601) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G020082P07AtanUp = N3.frac (45720472801) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G020082P07AtanH0 = N3.frac (8926952778802679374410774965917673014316746474943694226996531055932919981813477139135401837626695949881168872821856885814853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e3b2e08328655888
  have hBridge7 : q11EdgeS001G020082P07AtanP6 = N3.frac (341734245461715626278999101637748545616334126867672824010297297733124822045136741308191020966764291757773530361495637108411329107201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4876a3cf48f08768
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (91440945601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91440945601 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G020082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (91440945601 : Int) * (8926952778802679374410774965917673014316746474943694226996531055932919981813477139135401837626695949881168872821856885814853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (816289003429191590588540385086730567146643308598634853348767541901269224362092072408337387607698139298450985313997902859603241730811653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanH0) = N3.frac (816289003429191590588540385086730567146643308598634853348767541901269224362092072408337387607698139298450985313997902859603241730811653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (91440945601 : Int) * (341734245461715626278999101637748545616334126867672824010297297733124822045136741308191020966764291757773530361495637108411329107201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (31248502549263519710709602901585234767820075911946703225791641865851967468372154328568704723938544031611862058663244417829077284423674538372801 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanP6) = N3.frac (31248502549263519710709602901585234767820075911946703225791641865851967468372154328568704723938544031611862058663244417829077284423674538372801) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (31248502549263519710709602901585234767820075911946703225791641865851967468372154328568704723938544031611862058663244417829077284423674538372801 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (31248502549263519710709602901585234767820075911946703225791641865851967468372154328568704723938544031611862058663244417829077284423674538372801 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanP6) / (13 : Rat)) = N3.frac (31248502549263519710709602901585234767820075911946703225791641865851967468372154328568704723938544031611862058663244417829077284423674538372801) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((816289003429191590588540385086730567146643308598634853348767541901269224362092072408337387607698139298450985313997902859603241730811653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (31248502549263519710709602901585234767820075911946703225791641865851967468372154328568704723938544031611862058663244417829077284423674538372801 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12828827082669467476513138878884683339737498205215395936288215409656313943717302556080789915203012815855835093606765221726005115982849638310889544018734072540599 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanH0) - ((q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanP6) / (13 : Rat))) = N3.frac (12828827082669467476513138878884683339737498205215395936288215409656313943717302556080789915203012815855835093606765221726005115982849638310889544018734072540599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((816289003429191590588540385086730567146643308598634853348767541901269224362092072408337387607698139298450985313997902859603241730811653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (31248502549263519710709602901585234767820075911946703225791641865851967468372154328568704723938544031611862058663244417829077284423674538372801 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12828827082669684028635805275076278557285606190892336929414285200309668679795432910215345734232509796979571987716904291930071652266665193816470600083284996051529 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanH0) + ((q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanP6) / (13 : Rat))) = N3.frac (12828827082669684028635805275076278557285606190892336929414285200309668679795432910215345734232509796979571987716904291930071652266665193816470600083284996051529) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((45720472801 : Int) * 1099511627776 - (91440945601 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G020082P07AtanUp - q11EdgeS001G020082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12828827082669684028635805275076278557285606190892336929414285200309668679795432910215345734232509796979571987716904291930071652266665193816470600083284996051529 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12828827082810303192084789145138862604501639367134782532750628825800119405041757780190482076590828985392066983557798696042435413594990647880944140894906837029449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanH0) + ((q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G020082P07AtanUp - q11EdgeS001G020082P07AtanDown)) = N3.frac (12828827082810303192084789145138862604501639367134782532750628825800119405041757780190482076590828985392066983557798696042435413594990647880944140894906837029449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G020082P07AtanSeries.lo = N3.frac (12828827082669467476513138878884683339737498205215395936288215409656313943717302556080789915203012815855835093606765221726005115982849638310889544018734072540599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1da64b5baf1236bd
  have hBridge52 : q11EdgeS001G020082P07AtanSeries.hi = N3.frac (12828827082810303192084789145138862604501639367134782532750628825800119405041757780190482076590828985392066983557798696042435413594990647880944140894906837029449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ca28caa6a21622f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12828827082669467476513138878884683339737498205215395936288215409656313943717302556080789915203012815855835093606765221726005115982849638310889544018734072540599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12828827082669467476513138878884683339737498205215395936288215409656313943717302556080789915203012815855835093606765221726005115982849638310889544018734072540599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanH0) - ((q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanP6) / (13 : Rat))) = q11EdgeS001G020082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12828827082810303192084789145138862604501639367134782532750628825800119405041757780190482076590828985392066983557798696042435413594990647880944140894906837029449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12828827082810303192084789145138862604501639367134782532750628825800119405041757780190482076590828985392066983557798696042435413594990647880944140894906837029449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanH0) + ((q11EdgeS001G020082P07AtanDown * q11EdgeS001G020082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G020082P07AtanUp - q11EdgeS001G020082P07AtanDown)) = q11EdgeS001G020082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2977dbaeed930eac : q11EdgeS001G020082P07AtanShifted.lo = N3.frac (12828827082669467476513138878884683339737498205215395936288215409656313943717302556080789915203012815855835093606765221726005115982849638310889544018734072540599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be472fa6013b4af1 : q11EdgeS001G020082P07AtanShifted.hi = N3.frac (12828827082810303192084789145138862604501639367134782532750628825800119405041757780190482076590828985392066983557798696042435413594990647880944140894906837029449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P07AtanShifted_exact : atanS q11EdgeS001G020082P07AtanReduced = q11EdgeS001G020082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G020082P07AtanReduced q11EdgeS001G020082P07AtanRatio q11EdgeS001G020082P07AtanIndex q11EdgeS001G020082P07AtanSeries q11EdgeS001G020082P07AtanShifted
    q11EdgeS001G020082P07AtanIndex_exact q11EdgeS001G020082P07AtanRatio_exact q11EdgeS001G020082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P07AtanSeries.lo = N3.frac (12828827082669467476513138878884683339737498205215395936288215409656313943717302556080789915203012815855835093606765221726005115982849638310889544018734072540599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1da64b5baf1236bd
  have hBridge5 : q11EdgeS001G020082P07AtanSeries.hi = N3.frac (12828827082810303192084789145138862604501639367134782532750628825800119405041757780190482076590828985392066983557798696042435413594990647880944140894906837029449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ca28caa6a21622f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12828827082669467476513138878884683339737498205215395936288215409656313943717302556080789915203012815855835093606765221726005115982849638310889544018734072540599 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12828827082669467476513138878884683339737498205215395936288215409656313943717302556080789915203012815855835093606765221726005115982849638310889544018734072540599 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G020082P07AtanSeries.lo) = N3.frac (12828827082669467476513138878884683339737498205215395936288215409656313943717302556080789915203012815855835093606765221726005115982849638310889544018734072540599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12828827082810303192084789145138862604501639367134782532750628825800119405041757780190482076590828985392066983557798696042435413594990647880944140894906837029449 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12828827082810303192084789145138862604501639367134782532750628825800119405041757780190482076590828985392066983557798696042435413594990647880944140894906837029449 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G020082P07AtanSeries.hi) = N3.frac (12828827082810303192084789145138862604501639367134782532750628825800119405041757780190482076590828985392066983557798696042435413594990647880944140894906837029449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G020082P07AtanShifted.lo = N3.frac (12828827082669467476513138878884683339737498205215395936288215409656313943717302556080789915203012815855835093606765221726005115982849638310889544018734072540599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2977dbaeed930eac
  have hBridge17 : q11EdgeS001G020082P07AtanShifted.hi = N3.frac (12828827082810303192084789145138862604501639367134782532750628825800119405041757780190482076590828985392066983557798696042435413594990647880944140894906837029449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be472fa6013b4af1
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12828827082669467476513138878884683339737498205215395936288215409656313943717302556080789915203012815855835093606765221726005115982849638310889544018734072540599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12828827082669467476513138878884683339737498205215395936288215409656313943717302556080789915203012815855835093606765221726005115982849638310889544018734072540599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G020082P07AtanSeries.lo) = q11EdgeS001G020082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12828827082810303192084789145138862604501639367134782532750628825800119405041757780190482076590828985392066983557798696042435413594990647880944140894906837029449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12828827082810303192084789145138862604501639367134782532750628825800119405041757780190482076590828985392066983557798696042435413594990647880944140894906837029449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G020082P07AtanSeries.hi) = q11EdgeS001G020082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G020082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b4d5b9d4c8947e11 : q11EdgeS001G020082P07AtanPositive.lo = N3.frac (4387584137722237340857478454097500189194311715238190759484992286375628331100883854306540180693869434534699810245846736282359498685914035203076330321647159570170200956927249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4263eaab9985a676 : q11EdgeS001G020082P07AtanPositive.hi = N3.frac (4387584137724923568967691014613011464510407839232177651997164369255289766070593045445899161695307283802771626451539438106334319366126325922981420591685589880232485288457499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G020082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P07AtanPositive_exact : atanP q11EdgeS001G020082P07AtanMagnitude = q11EdgeS001G020082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G020082P07AtanMagnitude q11EdgeS001G020082P07AtanReduced q11EdgeS001G020082P07AtanShifted q11EdgeS001G020082P07AtanPositive
    q11EdgeS001G020082P07AtanReduced_exact q11EdgeS001G020082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P07AtanMagnitude = N3.frac (799156408502634032827) (66461887106250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (66461887106250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66461887106249999999 rfl
  have hInt7 : (1 : Int) * 66461887106250000000 < (799156408502634032827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732694521396384032826 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G020082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G020082P07AtanShifted.lo = N3.frac (12828827082669467476513138878884683339737498205215395936288215409656313943717302556080789915203012815855835093606765221726005115982849638310889544018734072540599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2977dbaeed930eac
  have hBridge24 : q11EdgeS001G020082P07AtanShifted.hi = N3.frac (12828827082810303192084789145138862604501639367134782532750628825800119405041757780190482076590828985392066983557798696042435413594990647880944140894906837029449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be472fa6013b4af1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12828827082810303192084789145138862604501639367134782532750628825800119405041757780190482076590828985392066983557798696042435413594990647880944140894906837029449 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4387584137722237340857478454097500189194311715238190759484992286375628331100883854306540180693869434534699810245846736282359498685914035203076330321647159570170200956927249307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082P07AtanShifted.hi) = N3.frac (4387584137722237340857478454097500189194311715238190759484992286375628331100883854306540180693869434534699810245846736282359498685914035203076330321647159570170200956927249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12828827082669467476513138878884683339737498205215395936288215409656313943717302556080789915203012815855835093606765221726005115982849638310889544018734072540599 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4387584137724923568967691014613011464510407839232177651997164369255289766070593045445899161695307283802771626451539438106334319366126325922981420591685589880232485288457499749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082P07AtanShifted.lo) = N3.frac (4387584137724923568967691014613011464510407839232177651997164369255289766070593045445899161695307283802771626451539438106334319366126325922981420591685589880232485288457499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G020082P07AtanPositive.lo = N3.frac (4387584137722237340857478454097500189194311715238190759484992286375628331100883854306540180693869434534699810245846736282359498685914035203076330321647159570170200956927249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4d5b9d4c8947e11
  have hBridge46 : q11EdgeS001G020082P07AtanPositive.hi = N3.frac (4387584137724923568967691014613011464510407839232177651997164369255289766070593045445899161695307283802771626451539438106334319366126325922981420591685589880232485288457499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4263eaab9985a676
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4387584137722237340857478454097500189194311715238190759484992286375628331100883854306540180693869434534699810245846736282359498685914035203076330321647159570170200956927249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4387584137722237340857478454097500189194311715238190759484992286375628331100883854306540180693869434534699810245846736282359498685914035203076330321647159570170200956927249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082P07AtanShifted.hi) = q11EdgeS001G020082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4387584137724923568967691014613011464510407839232177651997164369255289766070593045445899161695307283802771626451539438106334319366126325922981420591685589880232485288457499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4387584137724923568967691014613011464510407839232177651997164369255289766070593045445899161695307283802771626451539438106334319366126325922981420591685589880232485288457499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082P07AtanShifted.lo) = q11EdgeS001G020082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G020082P07AtanValue_exact : atanI q11EdgeS001G020082P07AtanArgument = q11EdgeS001G020082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G020082P07AtanArgument q11EdgeS001G020082P07AtanMagnitude q11EdgeS001G020082P07AtanPositive q11EdgeS001G020082P07AtanValue
    q11EdgeS001G020082P07AtanMagnitude_exact q11EdgeS001G020082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P07AtanArgument = N3.frac (799156408502634032827) (66461887106250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (66461887106250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66461887106249999999 rfl
  have hInt7 : (0 : Int) * 66461887106250000000 ≤ (799156408502634032827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799156408502634032827 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G020082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082P07AtanPositive.lo = N3.frac (4387584137722237340857478454097500189194311715238190759484992286375628331100883854306540180693869434534699810245846736282359498685914035203076330321647159570170200956927249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4d5b9d4c8947e11
  have hBridge10 : q11EdgeS001G020082P07AtanPositive.hi = N3.frac (4387584137724923568967691014613011464510407839232177651997164369255289766070593045445899161695307283802771626451539438106334319366126325922981420591685589880232485288457499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4263eaab9985a676
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1635877824883 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4387584137722237340857478454097500189194311715238190759484992286375628331100883854306540180693869434534699810245846736282359498685914035203076330321647159570170200956927249307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 437201704154806501720854923533885837423678823981427315080114179579532115708399541049260433911842252729282099873842682705837952782159381459105115572628240320112748749737951232 rfl
  have hInt13 : (4387584137722237340857478454097500189194311715238190759484992286375628331100883854306540180693869434534699810245846736282359498685914035203076330321647159570170200956927249307 : Int) * 1099511627776 < ((1635877824883 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2511795894498827708974027674338098238808293995298769753765383013938274821472571765445077592264564802447951713856676185266365873640028769142638554932640598079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G020082P07AtanPositive.lo) = N3.frac (1635877824883) 1099511627776 := root129_rdn_cert (1635877824883 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1635877824885 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4387584137724923568967691014613011464510407839232177651997164369255289766070593045445899161695307283802771626451539438106334319366126325922981420591685589880232485288457499749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 441743147538633032796680345344439987504564626767502986675542873378647181512337496650510652969608018741926906265283123271557449044555917895535357359878039225878453218101428223 rfl
  have hInt17 : (4387584137724923568967691014613011464510407839232177651997164369255289766070593045445899161695307283802771626451539438106334319366126325922981420591685589880232485288457499749 : Int) * 1099511627776 ≤ (1635877824885 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2507254451115001177898202252527544088727408192512694082169954320139159755668633809843827373206799036435306907465235744700646377377632232706208313145390799174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G020082P07AtanPositive.hi) = N3.frac (1635877824885) 1099511627776 := root129_rup_cert (1635877824885 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G020082P07AtanValue.lo = N3.frac (1635877824883) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G020082P07AtanValue.hi = N3.frac (1635877824885) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1635877824883 : Int) * 1099511627776 = (1635877824883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G020082P07AtanPositive.lo) = q11EdgeS001G020082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1635877824885 : Int) * 1099511627776 = (1635877824885 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G020082P07AtanPositive.hi) = q11EdgeS001G020082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G020082P07 : EV := ⟨⟨((-882638044849 : Rat) / 1099511627776), ((-441319022423 : Rat) / 549755813888)⟩, ⟨((135843197605 : Rat) / 549755813888), ((271686395211 : Rat) / 1099511627776)⟩, ⟨((1635877824883 : Rat) / 1099511627776), ((1635877824885 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G020082P07AtU_exact : edge q11EdgeS001G020082P07U q11EdgeS001G020082Y = q11EdgeS001G020082P07 := by
  refine q11Edge082_exact q11EdgeS001G020082P07U q11EdgeS001G020082Y q11EdgeS001G020082P07LogArgument q11EdgeS001G020082P07AtanArgument q11EdgeS001G020082P07LogValue q11EdgeS001G020082P07AtanValue q11EdgeS001G020082P07
    q11EdgeS001G020082P07LogArgument_exact q11EdgeS001G020082P07AtanArgument_exact q11EdgeS001G020082P07LogValue_exact q11EdgeS001G020082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P07U = N3.frac (799156408502634032827) (626347703495425005625) := rfl
  have hBridge5 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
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
  have hInt17 : 0 < (626347703495425005625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626347703495425005624 rfl
  have hInt18 : (0 : Int) * 626347703495425005625 ≤ (799156408502634032827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799156408502634032827 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G020082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002156325592680009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002156325592680008 rfl
  have hInt22 : (0 : Int) * 1002156325592680009 ≤ (106339019370000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106339019370000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G020082P07LogValue.lo = N3.frac (135843197605) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G020082P07LogValue.hi = N3.frac (271686395211) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (135843197605 : Int) * (549755813888 : Int) = (135843197605 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P07LogValue.lo) = N3.frac (135843197605) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (271686395211 : Int) * (1099511627776 : Int) = (271686395211 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P07LogValue.hi) = N3.frac (271686395211) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G020082P07AtanValue.lo = N3.frac (1635877824883) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G020082P07AtanValue.hi = N3.frac (1635877824885) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((135843197605 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-413912616283 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P07LogValue.lo) - (1 : Rat)) = N3.frac (-413912616283) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (626347703495425005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344338291512007076451838853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (799156408502634032827 : Int) * (-413912616283 : Int) * (344338291512007076451838853120000 : Int) = (-330780919862651159024298876722041 : Int) * 626347703495425005625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P07LogValue.lo) - (1 : Rat))) = N3.frac (-330780919862651159024298876722041) (344338291512007076451838853120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (106339019370000000 : Int) * (1635877824883 : Int) * (8608457287800176911295971328 : Int) = (1359044091462396913935234375 : Int) * 1002156325592680009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G020082Y * q11EdgeS001G020082P07AtanValue.lo) = N3.frac (1359044091462396913935234375) (8608457287800176911295971328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344338291512007076451838853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344338291512007076451838853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-330780919862651159024298876722041 : Int) * 8608457287800176911295971328 + (1359044091462396913935234375 : Int) * 344338291512007076451838853120000) * (344338291512007076451838853120000 : Int) = (-276419156204155282466889501722041 : Int) * 344338291512007076451838853120000 * 8608457287800176911295971328 := rfl
  have hBridge57 : ((q11EdgeS001G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P07AtanValue.lo)) = N3.frac (-276419156204155282466889501722041) (344338291512007076451838853120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((271686395211 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827825232565 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P07LogValue.hi) - (1 : Rat)) = N3.frac (-827825232565) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (626347703495425005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (137735316604802830580735541248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (799156408502634032827 : Int) * (-827825232565 : Int) * (137735316604802830580735541248000 : Int) = (-132312367944900632328019023882251 : Int) * 626347703495425005625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P07LogValue.hi) - (1 : Rat))) = N3.frac (-132312367944900632328019023882251) (137735316604802830580735541248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (106339019370000000 : Int) * (1635877824885 : Int) * (8608457287800176911295971328 : Int) = (1359044091464058461112890625 : Int) * 1002156325592680009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G020082Y * q11EdgeS001G020082P07AtanValue.hi) = N3.frac (1359044091464058461112890625) (8608457287800176911295971328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (137735316604802830580735541248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8608457287800176911295971328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (137735316604802830580735541248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-132312367944900632328019023882251 : Int) * 8608457287800176911295971328 + (1359044091464058461112890625 : Int) * 137735316604802830580735541248000) * (137735316604802830580735541248000 : Int) = (-110567662481475696950212773882251 : Int) * 137735316604802830580735541248000 * 8608457287800176911295971328 := rfl
  have hBridge77 : ((q11EdgeS001G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P07AtanValue.hi)) = N3.frac (-110567662481475696950212773882251) (137735316604802830580735541248000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344338291512007076451838853120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-882638044849 : Int) * 344338291512007076451838853120000 ≤ (-276419156204155282466889501722041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 303753967064764566724428571869184 rfl
  have hInt80 : (-276419156204155282466889501722041 : Int) * 1099511627776 < ((-882638044849 : Int)+1) * 344338291512007076451838853120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40584324447242509727410281250815 rfl
  have hBridge81 : (rdn ((q11EdgeS001G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P07AtanValue.lo))) = N3.frac (-882638044849) 1099511627776 := root129_rdn_cert (-882638044849 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (137735316604802830580735541248000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-882638044846 : Int)-1) * 137735316604802830580735541248000 < (-110567662481475696950212773882251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50997553399273869477026384052223 rfl
  have hInt84 : (-110567662481475696950212773882251 : Int) * 1099511627776 ≤ (-882638044846 : Int) * 137735316604802830580735541248000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86737763205528961103709157195776 rfl
  have hBridge85 : (rup ((q11EdgeS001G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P07AtanValue.hi))) = N3.frac (-882638044846) 1099511627776 := root129_rup_cert (-882638044846 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G020082P07.g.lo = N3.frac (-882638044849) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-882638044849 : Int) * 1099511627776 = (-882638044849 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P07AtanValue.lo))) = q11EdgeS001G020082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G020082P07.g.hi = N3.frac (-441319022423) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-882638044846 : Int) * 549755813888 = (-441319022423 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G020082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P07AtanValue.hi))) = q11EdgeS001G020082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G020082P07.l.lo = N3.frac (135843197605) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (135843197605 : Int) * 549755813888 = (135843197605 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P07LogValue.lo) = q11EdgeS001G020082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G020082P07.l.hi = N3.frac (271686395211) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (271686395211 : Int) * 1099511627776 = (271686395211 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P07LogValue.hi) = q11EdgeS001G020082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G020082P07.a.lo = N3.frac (1635877824883) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1635877824883 : Int) * 1099511627776 = (1635877824883 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G020082P07AtanValue.lo = q11EdgeS001G020082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G020082P07.a.hi = N3.frac (1635877824885) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1635877824885 : Int) * 1099511627776 = (1635877824885 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G020082P07AtanValue.hi = q11EdgeS001G020082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G020082P07_exact : edge (q11EdgeS001G020082X - pinnedEdge 7) q11EdgeS001G020082Y = q11EdgeS001G020082P07 := by
  rw [q11EdgeS001G020082P07U_exact]
  exact q11EdgeS001G020082P07AtU_exact

end Li2Lean.P0.Q11Data
end
