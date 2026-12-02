/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G019.Coordinates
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
def q11EdgeS004G019082P08U : Rat := ((190367877625071501599 : Rat) / 229218770443457005000)
def q11EdgeS004G019082P08LogArgument : Rat := ((66885159647980774840021852757228659556801 : Rat) / 52541244723610238664621815283570025000000)
def q11EdgeS004G019082P08AtanArgument : Rat := ((190367877625071501599 : Rat) / 175057792790000000000)
theorem q11EdgeS004G019082P08U_exact : q11EdgeS004G019082X - pinnedEdge 8 = q11EdgeS004G019082P08U := by
  have hBridge1 : q11EdgeS004G019082X = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((476891340679392757849 : Int) * 32 - (40 : Int) * 229218770443457005000) * (229218770443457005000 : Int) = (190367877625071501599 : Int) * 229218770443457005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G019082X - pinnedEdge 8) = N3.frac (190367877625071501599) (229218770443457005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G019082P08U = N3.frac (190367877625071501599) (229218770443457005000) := rfl
  have hInt9 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (190367877625071501599 : Int) * 229218770443457005000 = (190367877625071501599 : Int) * 229218770443457005000 := rfl
  have hBridge12 : (q11EdgeS004G019082X - pinnedEdge 8) = q11EdgeS004G019082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G019082P08LogArgument_exact : q11EdgeS004G019082P08U ^ 2 + q11EdgeS004G019082Y ^ 2 = q11EdgeS004G019082P08LogArgument := by
  have hBridge1 : q11EdgeS004G019082P08U = N3.frac (190367877625071501599) (229218770443457005000) := rfl
  have hInt2 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (190367877625071501599 : Int) * (190367877625071501599 : Int) * (52541244723610238664621815283570025000000 : Int) = (36239928831474198855921852757228659556801 : Int) * 229218770443457005000 * 229218770443457005000 := rfl
  have hBridge6 : (q11EdgeS004G019082P08U * q11EdgeS004G019082P08U) = N3.frac (36239928831474198855921852757228659556801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P08U ^ 2) = (q11EdgeS004G019082P08U * q11EdgeS004G019082P08U) := pow_two q11EdgeS004G019082P08U
  have hBridge8 : (q11EdgeS004G019082P08U ^ 2) = N3.frac (36239928831474198855921852757228659556801) (52541244723610238664621815283570025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt10 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2101649788944409546584872611342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35011558558000000 : Int) * (35011558558000000 : Int) * (2101649788944409546584872611342801 : Int) = (1225809232660263039364000000000000 : Int) * 45843754088691401 * 45843754088691401 := rfl
  have hBridge14 : (q11EdgeS004G019082Y * q11EdgeS004G019082Y) = N3.frac (1225809232660263039364000000000000) (2101649788944409546584872611342801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G019082Y ^ 2) = (q11EdgeS004G019082Y * q11EdgeS004G019082Y) := pow_two q11EdgeS004G019082Y
  have hBridge16 : (q11EdgeS004G019082Y ^ 2) = N3.frac (1225809232660263039364000000000000) (2101649788944409546584872611342801) := hBridge15.trans hBridge14
  have hInt17 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2101649788944409546584872611342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((36239928831474198855921852757228659556801 : Int) * 2101649788944409546584872611342801 + (1225809232660263039364000000000000 : Int) * 52541244723610238664621815283570025000000) * (52541244723610238664621815283570025000000 : Int) = (66885159647980774840021852757228659556801 : Int) * 52541244723610238664621815283570025000000 * 2101649788944409546584872611342801 := rfl
  have hBridge21 : ((q11EdgeS004G019082P08U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = N3.frac (66885159647980774840021852757228659556801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G019082P08LogArgument = N3.frac (66885159647980774840021852757228659556801) (52541244723610238664621815283570025000000) := rfl
  have hInt23 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66885159647980774840021852757228659556801 : Int) * 52541244723610238664621815283570025000000 = (66885159647980774840021852757228659556801 : Int) * 52541244723610238664621815283570025000000 := rfl
  have hBridge26 : ((q11EdgeS004G019082P08U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = q11EdgeS004G019082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G019082P08AtanArgument_exact : q11EdgeS004G019082P08U / q11EdgeS004G019082Y = q11EdgeS004G019082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G019082P08U = N3.frac (190367877625071501599) (229218770443457005000) := rfl
  have hBridge2 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35011558558000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (190367877625071501599 : Int) * 45843754088691401 * (175057792790000000000 : Int) = (190367877625071501599 : Int) * 229218770443457005000 * (35011558558000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G019082P08U / q11EdgeS004G019082Y) = N3.frac (190367877625071501599) (175057792790000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G019082P08AtanArgument = N3.frac (190367877625071501599) (175057792790000000000) := rfl
  have hInt10 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (190367877625071501599 : Int) * 175057792790000000000 = (190367877625071501599 : Int) * 175057792790000000000 := rfl
  have hBridge13 : (q11EdgeS004G019082P08U / q11EdgeS004G019082Y) = q11EdgeS004G019082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G019082P08LogK : Int := 0
def q11EdgeS004G019082P08LogDown : Rat := ((699840774095 : Rat) / 549755813888)
def q11EdgeS004G019082P08LogUp : Rat := ((1399681548191 : Rat) / 1099511627776)
def q11EdgeS004G019082P08LogY : Rat := ((150084960207 : Rat) / 1249596587983)
theorem q11EdgeS004G019082P08LogK_exact : logRed q11EdgeS004G019082P08LogArgument = q11EdgeS004G019082P08LogK := by
  have hBridge1 : q11EdgeS004G019082P08LogArgument = N3.frac (66885159647980774840021852757228659556801) (52541244723610238664621815283570025000000) := rfl
  have hInt2 : (52541244723610238664621815283570025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12046043708182075282396621097773515316799 : Int) * 66885159647980774840021852757228659556801 + (15334649203433464043274601718633734343378 : Int) * 52541244723610238664621815283570025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G019082P08LogArgument.num = (66885159647980774840021852757228659556801 : Int) ∧ q11EdgeS004G019082P08LogArgument.den = (52541244723610238664621815283570025000000 : Nat) := N3.canonical hInt2 (-12046043708182075282396621097773515316799) (15334649203433464043274601718633734343378) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 66885159647980774840021852757228659556801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (66885159647980774840021852757228659556801 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 66885159647980774840021852757228659556801 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 52541244723610238664621815283570025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (52541244723610238664621815283570025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 52541244723610238664621815283570025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66885159647980774840021852757228659556801 : Int) * 1 * (52541244723610238664621815283570025000000 : Int) = (66885159647980774840021852757228659556801 : Int) * 52541244723610238664621815283570025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G019082P08LogArgument / pow2z (0 : Int)) = N3.frac (66885159647980774840021852757228659556801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (52541244723610238664621815283570025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52541244723610238664621815283570024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (66885159647980774840021852757228659556801 : Int) * 3 ≤ (4 : Int) * 52541244723610238664621815283570025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9509499950498630138421702862594121329597 rfl
  have hBridge42 : (q11EdgeS004G019082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (52541244723610238664621815283570025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52541244723610238664621815283570024999999 rfl
  have hInt45 : (2 : Int) * 52541244723610238664621815283570025000000 ≤ (66885159647980774840021852757228659556801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95572989496721847190821927704545928670403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G019082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 135 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G019082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G019082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 66885159647980774840021852757228659556801 : Int) - (Nat.log2 52541244723610238664621815283570025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G019082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G019082P08LogDown_exact : rdn (q11EdgeS004G019082P08LogArgument / pow2z q11EdgeS004G019082P08LogK) = q11EdgeS004G019082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G019082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G019082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P08LogArgument = N3.frac (66885159647980774840021852757228659556801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66885159647980774840021852757228659556801 : Int) * 1 * (52541244723610238664621815283570025000000 : Int) = (66885159647980774840021852757228659556801 : Int) * 52541244723610238664621815283570025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P08LogArgument / pow2z q11EdgeS004G019082P08LogK) = N3.frac (66885159647980774840021852757228659556801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52541244723610238664621815283570025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1399681548190 : Int) * 52541244723610238664621815283570025000000 ≤ (66885159647980774840021852757228659556801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36525395672912719556380757659801491304576 rfl
  have hInt18 : (66885159647980774840021852757228659556801 : Int) * 1099511627776 < ((1399681548190 : Int)+1) * 52541244723610238664621815283570025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16015849050697519108241057623768533695423 rfl
  have hBridge19 : (rdn (q11EdgeS004G019082P08LogArgument / pow2z q11EdgeS004G019082P08LogK)) = N3.frac (1399681548190) 1099511627776 := root129_rdn_cert (1399681548190 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082P08LogDown = N3.frac (699840774095) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1399681548190 : Int) * 549755813888 = (699840774095 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G019082P08LogArgument / pow2z q11EdgeS004G019082P08LogK)) = q11EdgeS004G019082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082P08LogUp_exact : rup (q11EdgeS004G019082P08LogArgument / pow2z q11EdgeS004G019082P08LogK) = q11EdgeS004G019082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G019082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G019082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P08LogArgument = N3.frac (66885159647980774840021852757228659556801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66885159647980774840021852757228659556801 : Int) * 1 * (52541244723610238664621815283570025000000 : Int) = (66885159647980774840021852757228659556801 : Int) * 52541244723610238664621815283570025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P08LogArgument / pow2z q11EdgeS004G019082P08LogK) = N3.frac (66885159647980774840021852757228659556801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52541244723610238664621815283570025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1399681548191 : Int)-1) * 52541244723610238664621815283570025000000 < (66885159647980774840021852757228659556801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36525395672912719556380757659801491304575 rfl
  have hInt18 : (66885159647980774840021852757228659556801 : Int) * 1099511627776 ≤ (1399681548191 : Int) * 52541244723610238664621815283570025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16015849050697519108241057623768533695424 rfl
  have hBridge19 : (rup (q11EdgeS004G019082P08LogArgument / pow2z q11EdgeS004G019082P08LogK)) = N3.frac (1399681548191) 1099511627776 := root129_rup_cert (1399681548191 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082P08LogUp = N3.frac (1399681548191) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1399681548191 : Int) * 1099511627776 = (1399681548191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G019082P08LogArgument / pow2z q11EdgeS004G019082P08LogK)) = q11EdgeS004G019082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082P08LogY_exact : logCoordinate q11EdgeS004G019082P08LogDown = q11EdgeS004G019082P08LogY := by
  have hBridge1 : q11EdgeS004G019082P08LogDown = N3.frac (699840774095) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((699840774095 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (150084960207 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G019082P08LogDown - (1 : Rat)) = N3.frac (150084960207) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((699840774095 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1249596587983 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G019082P08LogDown + (1 : Rat)) = N3.frac (1249596587983) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150084960207 : Int) * 549755813888 * (1249596587983 : Int) = (150084960207 : Int) * 549755813888 * (1249596587983 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G019082P08LogDown - (1 : Rat)) / (q11EdgeS004G019082P08LogDown + (1 : Rat))) = N3.frac (150084960207) (1249596587983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G019082P08LogDown = ((q11EdgeS004G019082P08LogDown - (1 : Rat)) / (q11EdgeS004G019082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G019082P08LogDown = N3.frac (150084960207) (1249596587983) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G019082P08LogY = N3.frac (150084960207) (1249596587983) := rfl
  have hInt23 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150084960207 : Int) * 1249596587983 = (150084960207 : Int) * 1249596587983 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G019082P08LogDown = q11EdgeS004G019082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G019082P08LogH0 : Rat := ((513053306351799320348247840840545714233329514790691374039304464372443585982866868062294029471825324478246885940394395542804 : Rat) / 510576705196345295317360751798723298496441215653834337824027508578127333454121474064513873502175404799863057479486334724695)
def q11EdgeS004G019082P08LogH1 : Rat := ((329839738212006755717453295366332265640992617505555087913166840227062390530828668824607568861571223 : Rat) / 980940328794281028375534807642807926866083308163380140465757626286786696000374100976052416324297765)
def q11EdgeS004G019082P08LogH2 : Rat := ((42316918056985573854199190825810985432220530843180248083661825433768899744 : Rat) / 209402409049715995828532284514434116080619579774462625842673930742315286295)
def q11EdgeS004G019082P08LogH3 : Rat := ((27125296836100887864740474455417934505430019082871 : Rat) / 187745721162093327442653062169835250737228050479117)
def q11EdgeS004G019082P08LogH4 : Rat := ((17379137417209341021436820 : Rat) / 154587671637176790540820611)
def q11EdgeS004G019082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082P08LogP1 : Rat := ((22525495280336773482849 : Rat) / 1561491632698755460008289)
def q11EdgeS004G019082P08LogP2 : Rat := ((507397937624474257396802037284190245697156801 : Rat) / 2438256118988225031722767041166691568015948707521)
def q11EdgeS004G019082P08LogP3 : Rat := ((11429389849212707468117363231065475320364121332593543811969637206049 : Rat) / 3807316528176654469609677900262438474193083268626593197139526013496641569)
def q11EdgeS004G019082P08LogP4 : Rat := ((257452667105569869215456786382077790740234835035481860491032417239817623645240095180553601 : Rat) / 5945092901783521384094150349350351071915656413111394790701561371435070884850752127127590401965441)
def q11EdgeS004G019082P08LogP5 : Rat := ((5799248837796628582092896085516064361046332814304165568247423391513029825967288890852889089167278575704698689249 : Rat) / 9283212821751732642133831850885878154480749375524260687709591065056860608256754073900252245494098269088419226899751540449)
def q11EdgeS004G019082P08LogP6 : Rat := ((130630952325286475954859409374564069257305669208326415299628263282555775383855542107558608572519706364134088721607627736832510882190401 : Rat) / 14495659145727133747811207558484111693592353984520498811906750143802407691899472954693737792625129139002071645076854071407877191271921642058781761)
theorem q11EdgeS004G019082P08LogH6_exact : hsum (q11EdgeS004G019082P08LogY ^ 2) 6 0 = q11EdgeS004G019082P08LogH6 := by
  have hBridge1 : q11EdgeS004G019082P08LogY = N3.frac (150084960207) (1249596587983) := rfl
  have hInt2 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (150084960207 : Int) * (150084960207 : Int) * (1561491632698755460008289 : Int) = (22525495280336773482849 : Int) * 1249596587983 * 1249596587983 := rfl
  have hBridge6 : (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) = N3.frac (22525495280336773482849) (1561491632698755460008289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P08LogY ^ 2) = (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) := pow_two q11EdgeS004G019082P08LogY
  have hBridge8 : (q11EdgeS004G019082P08LogY ^ 2) = N3.frac (22525495280336773482849) (1561491632698755460008289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G019082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G019082P08LogH5_exact : hsum (q11EdgeS004G019082P08LogY ^ 2) 5 1 = q11EdgeS004G019082P08LogH5 := by
  have hBridge1 : q11EdgeS004G019082P08LogY = N3.frac (150084960207) (1249596587983) := rfl
  have hInt2 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (150084960207 : Int) * (150084960207 : Int) * (1561491632698755460008289 : Int) = (22525495280336773482849 : Int) * 1249596587983 * 1249596587983 := rfl
  have hBridge6 : (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) = N3.frac (22525495280336773482849) (1561491632698755460008289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P08LogY ^ 2) = (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) := pow_two q11EdgeS004G019082P08LogY
  have hBridge8 : (q11EdgeS004G019082P08LogY ^ 2) = N3.frac (22525495280336773482849) (1561491632698755460008289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22525495280336773482849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1561491632698755460008289 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G019082P08LogY ^ 2) * q11EdgeS004G019082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082P08LogY ^ 2) * q11EdgeS004G019082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082P08LogY ^ 2) * q11EdgeS004G019082P08LogH6)) = q11EdgeS004G019082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P08LogY ^ 2) 5 0 q11EdgeS004G019082P08LogH6 q11EdgeS004G019082P08LogH5 q11EdgeS004G019082P08LogH6_exact hBridge32
theorem q11EdgeS004G019082P08LogH4_exact : hsum (q11EdgeS004G019082P08LogY ^ 2) 4 2 = q11EdgeS004G019082P08LogH4 := by
  have hBridge1 : q11EdgeS004G019082P08LogY = N3.frac (150084960207) (1249596587983) := rfl
  have hInt2 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (150084960207 : Int) * (150084960207 : Int) * (1561491632698755460008289 : Int) = (22525495280336773482849 : Int) * 1249596587983 * 1249596587983 := rfl
  have hBridge6 : (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) = N3.frac (22525495280336773482849) (1561491632698755460008289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P08LogY ^ 2) = (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) := pow_two q11EdgeS004G019082P08LogY
  have hBridge8 : (q11EdgeS004G019082P08LogY ^ 2) = N3.frac (22525495280336773482849) (1561491632698755460008289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P08LogH4 = N3.frac (17379137417209341021436820) (154587671637176790540820611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17176407959686310060091179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22525495280336773482849 : Int) * (1 : Int) * (17176407959686310060091179 : Int) = (22525495280336773482849 : Int) * 1561491632698755460008289 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G019082P08LogY ^ 2) * q11EdgeS004G019082P08LogH5) = N3.frac (22525495280336773482849) (17176407959686310060091179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17176407959686310060091179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (154587671637176790540820611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17176407959686310060091179 + (22525495280336773482849 : Int) * 9) * (154587671637176790540820611 : Int) = (17379137417209341021436820 : Int) * 9 * 17176407959686310060091179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082P08LogY ^ 2) * q11EdgeS004G019082P08LogH5)) = N3.frac (17379137417209341021436820) (154587671637176790540820611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (154587671637176790540820611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154587671637176790540820611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17379137417209341021436820 : Int) * 154587671637176790540820611 = (17379137417209341021436820 : Int) * 154587671637176790540820611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082P08LogY ^ 2) * q11EdgeS004G019082P08LogH5)) = q11EdgeS004G019082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P08LogY ^ 2) 4 1 q11EdgeS004G019082P08LogH5 q11EdgeS004G019082P08LogH4 q11EdgeS004G019082P08LogH5_exact hBridge32
theorem q11EdgeS004G019082P08LogH3_exact : hsum (q11EdgeS004G019082P08LogY ^ 2) 3 3 = q11EdgeS004G019082P08LogH3 := by
  have hBridge1 : q11EdgeS004G019082P08LogY = N3.frac (150084960207) (1249596587983) := rfl
  have hInt2 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (150084960207 : Int) * (150084960207 : Int) * (1561491632698755460008289 : Int) = (22525495280336773482849 : Int) * 1249596587983 * 1249596587983 := rfl
  have hBridge6 : (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) = N3.frac (22525495280336773482849) (1561491632698755460008289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P08LogY ^ 2) = (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) := pow_two q11EdgeS004G019082P08LogY
  have hBridge8 : (q11EdgeS004G019082P08LogY ^ 2) = N3.frac (22525495280336773482849) (1561491632698755460008289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P08LogH3 = N3.frac (27125296836100887864740474455417934505430019082871) (187745721162093327442653062169835250737228050479117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P08LogH4 = N3.frac (17379137417209341021436820) (154587671637176790540820611) := rfl
  have hInt19 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (154587671637176790540820611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26820817308870475348950437452833607248175435782731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22525495280336773482849 : Int) * (17379137417209341021436820 : Int) * (26820817308870475348950437452833607248175435782731 : Int) = (43497075318630359398576714654903893893511900020 : Int) * 1561491632698755460008289 * 154587671637176790540820611 := rfl
  have hBridge23 : ((q11EdgeS004G019082P08LogY ^ 2) * q11EdgeS004G019082P08LogH4) = N3.frac (43497075318630359398576714654903893893511900020) (26820817308870475348950437452833607248175435782731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26820817308870475348950437452833607248175435782731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (187745721162093327442653062169835250737228050479117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26820817308870475348950437452833607248175435782731 + (43497075318630359398576714654903893893511900020 : Int) * 7) * (187745721162093327442653062169835250737228050479117 : Int) = (27125296836100887864740474455417934505430019082871 : Int) * 7 * 26820817308870475348950437452833607248175435782731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082P08LogY ^ 2) * q11EdgeS004G019082P08LogH4)) = N3.frac (27125296836100887864740474455417934505430019082871) (187745721162093327442653062169835250737228050479117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (187745721162093327442653062169835250737228050479117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187745721162093327442653062169835250737228050479117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27125296836100887864740474455417934505430019082871 : Int) * 187745721162093327442653062169835250737228050479117 = (27125296836100887864740474455417934505430019082871 : Int) * 187745721162093327442653062169835250737228050479117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082P08LogY ^ 2) * q11EdgeS004G019082P08LogH4)) = q11EdgeS004G019082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P08LogY ^ 2) 3 2 q11EdgeS004G019082P08LogH4 q11EdgeS004G019082P08LogH3 q11EdgeS004G019082P08LogH4_exact hBridge32
theorem q11EdgeS004G019082P08LogH2_exact : hsum (q11EdgeS004G019082P08LogY ^ 2) 2 4 = q11EdgeS004G019082P08LogH2 := by
  have hBridge1 : q11EdgeS004G019082P08LogY = N3.frac (150084960207) (1249596587983) := rfl
  have hInt2 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (150084960207 : Int) * (150084960207 : Int) * (1561491632698755460008289 : Int) = (22525495280336773482849 : Int) * 1249596587983 * 1249596587983 := rfl
  have hBridge6 : (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) = N3.frac (22525495280336773482849) (1561491632698755460008289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P08LogY ^ 2) = (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) := pow_two q11EdgeS004G019082P08LogY
  have hBridge8 : (q11EdgeS004G019082P08LogY ^ 2) = N3.frac (22525495280336773482849) (1561491632698755460008289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P08LogH2 = N3.frac (42316918056985573854199190825810985432220530843180248083661825433768899744) (209402409049715995828532284514434116080619579774462625842673930742315286295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P08LogH3 = N3.frac (27125296836100887864740474455417934505430019082871) (187745721162093327442653062169835250737228050479117) := rfl
  have hInt19 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (187745721162093327442653062169835250737228050479117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41880481809943199165706456902886823216123915954892525168534786148463057259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22525495280336773482849 : Int) * (27125296836100887864740474455417934505430019082871 : Int) * (41880481809943199165706456902886823216123915954892525168534786148463057259 : Int) = (87287249408474937698546784584832443219322977657544583025407857061168497 : Int) * 1561491632698755460008289 * 187745721162093327442653062169835250737228050479117 := rfl
  have hBridge23 : ((q11EdgeS004G019082P08LogY ^ 2) * q11EdgeS004G019082P08LogH3) = N3.frac (87287249408474937698546784584832443219322977657544583025407857061168497) (41880481809943199165706456902886823216123915954892525168534786148463057259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41880481809943199165706456902886823216123915954892525168534786148463057259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (209402409049715995828532284514434116080619579774462625842673930742315286295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41880481809943199165706456902886823216123915954892525168534786148463057259 + (87287249408474937698546784584832443219322977657544583025407857061168497 : Int) * 5) * (209402409049715995828532284514434116080619579774462625842673930742315286295 : Int) = (42316918056985573854199190825810985432220530843180248083661825433768899744 : Int) * 5 * 41880481809943199165706456902886823216123915954892525168534786148463057259 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082P08LogY ^ 2) * q11EdgeS004G019082P08LogH3)) = N3.frac (42316918056985573854199190825810985432220530843180248083661825433768899744) (209402409049715995828532284514434116080619579774462625842673930742315286295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (209402409049715995828532284514434116080619579774462625842673930742315286295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (209402409049715995828532284514434116080619579774462625842673930742315286295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42316918056985573854199190825810985432220530843180248083661825433768899744 : Int) * 209402409049715995828532284514434116080619579774462625842673930742315286295 = (42316918056985573854199190825810985432220530843180248083661825433768899744 : Int) * 209402409049715995828532284514434116080619579774462625842673930742315286295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082P08LogY ^ 2) * q11EdgeS004G019082P08LogH3)) = q11EdgeS004G019082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P08LogY ^ 2) 2 3 q11EdgeS004G019082P08LogH3 q11EdgeS004G019082P08LogH2 q11EdgeS004G019082P08LogH3_exact hBridge32
theorem q11EdgeS004G019082P08LogH1_exact : hsum (q11EdgeS004G019082P08LogY ^ 2) 1 5 = q11EdgeS004G019082P08LogH1 := by
  have hBridge1 : q11EdgeS004G019082P08LogY = N3.frac (150084960207) (1249596587983) := rfl
  have hInt2 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (150084960207 : Int) * (150084960207 : Int) * (1561491632698755460008289 : Int) = (22525495280336773482849 : Int) * 1249596587983 * 1249596587983 := rfl
  have hBridge6 : (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) = N3.frac (22525495280336773482849) (1561491632698755460008289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P08LogY ^ 2) = (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) := pow_two q11EdgeS004G019082P08LogY
  have hBridge8 : (q11EdgeS004G019082P08LogY ^ 2) = N3.frac (22525495280336773482849) (1561491632698755460008289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P08LogH1 = N3.frac (329839738212006755717453295366332265640992617505555087913166840227062390530828668824607568861571223) (980940328794281028375534807642807926866083308163380140465757626286786696000374100976052416324297765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P08LogH2 = N3.frac (42316918056985573854199190825810985432220530843180248083661825433768899744) (209402409049715995828532284514434116080619579774462625842673930742315286295) := rfl
  have hInt19 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (209402409049715995828532284514434116080619579774462625842673930742315286295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (326980109598093676125178269214269308955361102721126713488585875428928898666791366992017472108099255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22525495280336773482849 : Int) * (42316918056985573854199190825810985432220530843180248083661825433768899744 : Int) * (326980109598093676125178269214269308955361102721126713488585875428928898666791366992017472108099255 : Int) = (953209537971026530758342050687652228543838261476124808193654932711163954679100610863365584490656 : Int) * 1561491632698755460008289 * 209402409049715995828532284514434116080619579774462625842673930742315286295 := rfl
  have hBridge23 : ((q11EdgeS004G019082P08LogY ^ 2) * q11EdgeS004G019082P08LogH2) = N3.frac (953209537971026530758342050687652228543838261476124808193654932711163954679100610863365584490656) (326980109598093676125178269214269308955361102721126713488585875428928898666791366992017472108099255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326980109598093676125178269214269308955361102721126713488585875428928898666791366992017472108099255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (980940328794281028375534807642807926866083308163380140465757626286786696000374100976052416324297765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 326980109598093676125178269214269308955361102721126713488585875428928898666791366992017472108099255 + (953209537971026530758342050687652228543838261476124808193654932711163954679100610863365584490656 : Int) * 3) * (980940328794281028375534807642807926866083308163380140465757626286786696000374100976052416324297765 : Int) = (329839738212006755717453295366332265640992617505555087913166840227062390530828668824607568861571223 : Int) * 3 * 326980109598093676125178269214269308955361102721126713488585875428928898666791366992017472108099255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082P08LogY ^ 2) * q11EdgeS004G019082P08LogH2)) = N3.frac (329839738212006755717453295366332265640992617505555087913166840227062390530828668824607568861571223) (980940328794281028375534807642807926866083308163380140465757626286786696000374100976052416324297765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (980940328794281028375534807642807926866083308163380140465757626286786696000374100976052416324297765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (980940328794281028375534807642807926866083308163380140465757626286786696000374100976052416324297765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (329839738212006755717453295366332265640992617505555087913166840227062390530828668824607568861571223 : Int) * 980940328794281028375534807642807926866083308163380140465757626286786696000374100976052416324297765 = (329839738212006755717453295366332265640992617505555087913166840227062390530828668824607568861571223 : Int) * 980940328794281028375534807642807926866083308163380140465757626286786696000374100976052416324297765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082P08LogY ^ 2) * q11EdgeS004G019082P08LogH2)) = q11EdgeS004G019082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P08LogY ^ 2) 1 4 q11EdgeS004G019082P08LogH2 q11EdgeS004G019082P08LogH1 q11EdgeS004G019082P08LogH2_exact hBridge32
theorem q11EdgeS004G019082P08LogH0_exact : hsum (q11EdgeS004G019082P08LogY ^ 2) 0 6 = q11EdgeS004G019082P08LogH0 := by
  have hBridge1 : q11EdgeS004G019082P08LogY = N3.frac (150084960207) (1249596587983) := rfl
  have hInt2 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (150084960207 : Int) * (150084960207 : Int) * (1561491632698755460008289 : Int) = (22525495280336773482849 : Int) * 1249596587983 * 1249596587983 := rfl
  have hBridge6 : (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) = N3.frac (22525495280336773482849) (1561491632698755460008289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P08LogY ^ 2) = (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) := pow_two q11EdgeS004G019082P08LogY
  have hBridge8 : (q11EdgeS004G019082P08LogY ^ 2) = N3.frac (22525495280336773482849) (1561491632698755460008289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P08LogH0 = N3.frac (513053306351799320348247840840545714233329514790691374039304464372443585982866868062294029471825324478246885940394395542804) (510576705196345295317360751798723298496441215653834337824027508578127333454121474064513873502175404799863057479486334724695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P08LogH1 = N3.frac (329839738212006755717453295366332265640992617505555087913166840227062390530828668824607568861571223) (980940328794281028375534807642807926866083308163380140465757626286786696000374100976052416324297765) := rfl
  have hInt19 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (980940328794281028375534807642807926866083308163380140465757626286786696000374100976052416324297765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (510576705196345295317360751798723298496441215653834337824027508578127333454121474064513873502175404799863057479486334724695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22525495280336773482849 : Int) * (329839738212006755717453295366332265640992617505555087913166840227062390530828668824607568861571223 : Int) * (510576705196345295317360751798723298496441215653834337824027508578127333454121474064513873502175404799863057479486334724695 : Int) = (2476601155454025030887089041822415736888299136857036215276955794316252528745393997780155969649919678383828460908060818109 : Int) * 1561491632698755460008289 * 980940328794281028375534807642807926866083308163380140465757626286786696000374100976052416324297765 := rfl
  have hBridge23 : ((q11EdgeS004G019082P08LogY ^ 2) * q11EdgeS004G019082P08LogH1) = N3.frac (2476601155454025030887089041822415736888299136857036215276955794316252528745393997780155969649919678383828460908060818109) (510576705196345295317360751798723298496441215653834337824027508578127333454121474064513873502175404799863057479486334724695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (510576705196345295317360751798723298496441215653834337824027508578127333454121474064513873502175404799863057479486334724695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (510576705196345295317360751798723298496441215653834337824027508578127333454121474064513873502175404799863057479486334724695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 510576705196345295317360751798723298496441215653834337824027508578127333454121474064513873502175404799863057479486334724695 + (2476601155454025030887089041822415736888299136857036215276955794316252528745393997780155969649919678383828460908060818109 : Int) * 1) * (510576705196345295317360751798723298496441215653834337824027508578127333454121474064513873502175404799863057479486334724695 : Int) = (513053306351799320348247840840545714233329514790691374039304464372443585982866868062294029471825324478246885940394395542804 : Int) * 1 * 510576705196345295317360751798723298496441215653834337824027508578127333454121474064513873502175404799863057479486334724695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082P08LogY ^ 2) * q11EdgeS004G019082P08LogH1)) = N3.frac (513053306351799320348247840840545714233329514790691374039304464372443585982866868062294029471825324478246885940394395542804) (510576705196345295317360751798723298496441215653834337824027508578127333454121474064513873502175404799863057479486334724695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (510576705196345295317360751798723298496441215653834337824027508578127333454121474064513873502175404799863057479486334724695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (510576705196345295317360751798723298496441215653834337824027508578127333454121474064513873502175404799863057479486334724695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (513053306351799320348247840840545714233329514790691374039304464372443585982866868062294029471825324478246885940394395542804 : Int) * 510576705196345295317360751798723298496441215653834337824027508578127333454121474064513873502175404799863057479486334724695 = (513053306351799320348247840840545714233329514790691374039304464372443585982866868062294029471825324478246885940394395542804 : Int) * 510576705196345295317360751798723298496441215653834337824027508578127333454121474064513873502175404799863057479486334724695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082P08LogY ^ 2) * q11EdgeS004G019082P08LogH1)) = q11EdgeS004G019082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P08LogY ^ 2) 0 5 q11EdgeS004G019082P08LogH1 q11EdgeS004G019082P08LogH0 q11EdgeS004G019082P08LogH1_exact hBridge32
theorem q11EdgeS004G019082P08LogP0_exact : (q11EdgeS004G019082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G019082P08LogP0 := by
  have hBridge1 : q11EdgeS004G019082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G019082P08LogP1_exact : (q11EdgeS004G019082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G019082P08LogP1 := by
  have hBridge1 : q11EdgeS004G019082P08LogP1 = N3.frac (22525495280336773482849) (1561491632698755460008289) := rfl
  have hBridge2 : q11EdgeS004G019082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082P08LogY = N3.frac (150084960207) (1249596587983) := rfl
  have hInt4 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (150084960207 : Int) * (150084960207 : Int) * (1561491632698755460008289 : Int) = (22525495280336773482849 : Int) * 1249596587983 * 1249596587983 := rfl
  have hBridge8 : (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) = N3.frac (22525495280336773482849) (1561491632698755460008289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P08LogY ^ 2) = (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) := pow_two q11EdgeS004G019082P08LogY
  have hBridge10 : (q11EdgeS004G019082P08LogY ^ 2) = N3.frac (22525495280336773482849) (1561491632698755460008289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (22525495280336773482849 : Int) * (1561491632698755460008289 : Int) = (22525495280336773482849 : Int) * 1 * 1561491632698755460008289 := rfl
  have hBridge15 : (q11EdgeS004G019082P08LogP0 * (q11EdgeS004G019082P08LogY ^ 2)) = N3.frac (22525495280336773482849) (1561491632698755460008289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22525495280336773482849 : Int) * 1561491632698755460008289 = (22525495280336773482849 : Int) * 1561491632698755460008289 := rfl
  have hBridge19 : (q11EdgeS004G019082P08LogP0 * (q11EdgeS004G019082P08LogY ^ 2)) = q11EdgeS004G019082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P08LogY ^ 2) 0 q11EdgeS004G019082P08LogP0 q11EdgeS004G019082P08LogP1 q11EdgeS004G019082P08LogP0_exact hBridge19
theorem q11EdgeS004G019082P08LogP2_exact : (q11EdgeS004G019082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G019082P08LogP2 := by
  have hBridge1 : q11EdgeS004G019082P08LogP2 = N3.frac (507397937624474257396802037284190245697156801) (2438256118988225031722767041166691568015948707521) := rfl
  have hBridge2 : q11EdgeS004G019082P08LogP1 = N3.frac (22525495280336773482849) (1561491632698755460008289) := rfl
  have hBridge3 : q11EdgeS004G019082P08LogY = N3.frac (150084960207) (1249596587983) := rfl
  have hInt4 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (150084960207 : Int) * (150084960207 : Int) * (1561491632698755460008289 : Int) = (22525495280336773482849 : Int) * 1249596587983 * 1249596587983 := rfl
  have hBridge8 : (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) = N3.frac (22525495280336773482849) (1561491632698755460008289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P08LogY ^ 2) = (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) := pow_two q11EdgeS004G019082P08LogY
  have hBridge10 : (q11EdgeS004G019082P08LogY ^ 2) = N3.frac (22525495280336773482849) (1561491632698755460008289) := hBridge9.trans hBridge8
  have hInt11 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2438256118988225031722767041166691568015948707521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22525495280336773482849 : Int) * (22525495280336773482849 : Int) * (2438256118988225031722767041166691568015948707521 : Int) = (507397937624474257396802037284190245697156801 : Int) * 1561491632698755460008289 * 1561491632698755460008289 := rfl
  have hBridge15 : (q11EdgeS004G019082P08LogP1 * (q11EdgeS004G019082P08LogY ^ 2)) = N3.frac (507397937624474257396802037284190245697156801) (2438256118988225031722767041166691568015948707521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2438256118988225031722767041166691568015948707521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2438256118988225031722767041166691568015948707521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (507397937624474257396802037284190245697156801 : Int) * 2438256118988225031722767041166691568015948707521 = (507397937624474257396802037284190245697156801 : Int) * 2438256118988225031722767041166691568015948707521 := rfl
  have hBridge19 : (q11EdgeS004G019082P08LogP1 * (q11EdgeS004G019082P08LogY ^ 2)) = q11EdgeS004G019082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P08LogY ^ 2) 1 q11EdgeS004G019082P08LogP1 q11EdgeS004G019082P08LogP2 q11EdgeS004G019082P08LogP1_exact hBridge19
theorem q11EdgeS004G019082P08LogP3_exact : (q11EdgeS004G019082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G019082P08LogP3 := by
  have hBridge1 : q11EdgeS004G019082P08LogP3 = N3.frac (11429389849212707468117363231065475320364121332593543811969637206049) (3807316528176654469609677900262438474193083268626593197139526013496641569) := rfl
  have hBridge2 : q11EdgeS004G019082P08LogP2 = N3.frac (507397937624474257396802037284190245697156801) (2438256118988225031722767041166691568015948707521) := rfl
  have hBridge3 : q11EdgeS004G019082P08LogY = N3.frac (150084960207) (1249596587983) := rfl
  have hInt4 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (150084960207 : Int) * (150084960207 : Int) * (1561491632698755460008289 : Int) = (22525495280336773482849 : Int) * 1249596587983 * 1249596587983 := rfl
  have hBridge8 : (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) = N3.frac (22525495280336773482849) (1561491632698755460008289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P08LogY ^ 2) = (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) := pow_two q11EdgeS004G019082P08LogY
  have hBridge10 : (q11EdgeS004G019082P08LogY ^ 2) = N3.frac (22525495280336773482849) (1561491632698755460008289) := hBridge9.trans hBridge8
  have hInt11 : (2438256118988225031722767041166691568015948707521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3807316528176654469609677900262438474193083268626593197139526013496641569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (507397937624474257396802037284190245697156801 : Int) * (22525495280336773482849 : Int) * (3807316528176654469609677900262438474193083268626593197139526013496641569 : Int) = (11429389849212707468117363231065475320364121332593543811969637206049 : Int) * 2438256118988225031722767041166691568015948707521 * 1561491632698755460008289 := rfl
  have hBridge15 : (q11EdgeS004G019082P08LogP2 * (q11EdgeS004G019082P08LogY ^ 2)) = N3.frac (11429389849212707468117363231065475320364121332593543811969637206049) (3807316528176654469609677900262438474193083268626593197139526013496641569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3807316528176654469609677900262438474193083268626593197139526013496641569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3807316528176654469609677900262438474193083268626593197139526013496641569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11429389849212707468117363231065475320364121332593543811969637206049 : Int) * 3807316528176654469609677900262438474193083268626593197139526013496641569 = (11429389849212707468117363231065475320364121332593543811969637206049 : Int) * 3807316528176654469609677900262438474193083268626593197139526013496641569 := rfl
  have hBridge19 : (q11EdgeS004G019082P08LogP2 * (q11EdgeS004G019082P08LogY ^ 2)) = q11EdgeS004G019082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P08LogY ^ 2) 2 q11EdgeS004G019082P08LogP2 q11EdgeS004G019082P08LogP3 q11EdgeS004G019082P08LogP2_exact hBridge19
theorem q11EdgeS004G019082P08LogP4_exact : (q11EdgeS004G019082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G019082P08LogP4 := by
  have hBridge1 : q11EdgeS004G019082P08LogP4 = N3.frac (257452667105569869215456786382077790740234835035481860491032417239817623645240095180553601) (5945092901783521384094150349350351071915656413111394790701561371435070884850752127127590401965441) := rfl
  have hBridge2 : q11EdgeS004G019082P08LogP3 = N3.frac (11429389849212707468117363231065475320364121332593543811969637206049) (3807316528176654469609677900262438474193083268626593197139526013496641569) := rfl
  have hBridge3 : q11EdgeS004G019082P08LogY = N3.frac (150084960207) (1249596587983) := rfl
  have hInt4 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (150084960207 : Int) * (150084960207 : Int) * (1561491632698755460008289 : Int) = (22525495280336773482849 : Int) * 1249596587983 * 1249596587983 := rfl
  have hBridge8 : (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) = N3.frac (22525495280336773482849) (1561491632698755460008289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P08LogY ^ 2) = (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) := pow_two q11EdgeS004G019082P08LogY
  have hBridge10 : (q11EdgeS004G019082P08LogY ^ 2) = N3.frac (22525495280336773482849) (1561491632698755460008289) := hBridge9.trans hBridge8
  have hInt11 : (3807316528176654469609677900262438474193083268626593197139526013496641569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5945092901783521384094150349350351071915656413111394790701561371435070884850752127127590401965441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11429389849212707468117363231065475320364121332593543811969637206049 : Int) * (22525495280336773482849 : Int) * (5945092901783521384094150349350351071915656413111394790701561371435070884850752127127590401965441 : Int) = (257452667105569869215456786382077790740234835035481860491032417239817623645240095180553601 : Int) * 3807316528176654469609677900262438474193083268626593197139526013496641569 * 1561491632698755460008289 := rfl
  have hBridge15 : (q11EdgeS004G019082P08LogP3 * (q11EdgeS004G019082P08LogY ^ 2)) = N3.frac (257452667105569869215456786382077790740234835035481860491032417239817623645240095180553601) (5945092901783521384094150349350351071915656413111394790701561371435070884850752127127590401965441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5945092901783521384094150349350351071915656413111394790701561371435070884850752127127590401965441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5945092901783521384094150349350351071915656413111394790701561371435070884850752127127590401965441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (257452667105569869215456786382077790740234835035481860491032417239817623645240095180553601 : Int) * 5945092901783521384094150349350351071915656413111394790701561371435070884850752127127590401965441 = (257452667105569869215456786382077790740234835035481860491032417239817623645240095180553601 : Int) * 5945092901783521384094150349350351071915656413111394790701561371435070884850752127127590401965441 := rfl
  have hBridge19 : (q11EdgeS004G019082P08LogP3 * (q11EdgeS004G019082P08LogY ^ 2)) = q11EdgeS004G019082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P08LogY ^ 2) 3 q11EdgeS004G019082P08LogP3 q11EdgeS004G019082P08LogP4 q11EdgeS004G019082P08LogP3_exact hBridge19
theorem q11EdgeS004G019082P08LogP5_exact : (q11EdgeS004G019082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G019082P08LogP5 := by
  have hBridge1 : q11EdgeS004G019082P08LogP5 = N3.frac (5799248837796628582092896085516064361046332814304165568247423391513029825967288890852889089167278575704698689249) (9283212821751732642133831850885878154480749375524260687709591065056860608256754073900252245494098269088419226899751540449) := rfl
  have hBridge2 : q11EdgeS004G019082P08LogP4 = N3.frac (257452667105569869215456786382077790740234835035481860491032417239817623645240095180553601) (5945092901783521384094150349350351071915656413111394790701561371435070884850752127127590401965441) := rfl
  have hBridge3 : q11EdgeS004G019082P08LogY = N3.frac (150084960207) (1249596587983) := rfl
  have hInt4 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (150084960207 : Int) * (150084960207 : Int) * (1561491632698755460008289 : Int) = (22525495280336773482849 : Int) * 1249596587983 * 1249596587983 := rfl
  have hBridge8 : (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) = N3.frac (22525495280336773482849) (1561491632698755460008289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P08LogY ^ 2) = (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) := pow_two q11EdgeS004G019082P08LogY
  have hBridge10 : (q11EdgeS004G019082P08LogY ^ 2) = N3.frac (22525495280336773482849) (1561491632698755460008289) := hBridge9.trans hBridge8
  have hInt11 : (5945092901783521384094150349350351071915656413111394790701561371435070884850752127127590401965441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9283212821751732642133831850885878154480749375524260687709591065056860608256754073900252245494098269088419226899751540449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (257452667105569869215456786382077790740234835035481860491032417239817623645240095180553601 : Int) * (22525495280336773482849 : Int) * (9283212821751732642133831850885878154480749375524260687709591065056860608256754073900252245494098269088419226899751540449 : Int) = (5799248837796628582092896085516064361046332814304165568247423391513029825967288890852889089167278575704698689249 : Int) * 5945092901783521384094150349350351071915656413111394790701561371435070884850752127127590401965441 * 1561491632698755460008289 := rfl
  have hBridge15 : (q11EdgeS004G019082P08LogP4 * (q11EdgeS004G019082P08LogY ^ 2)) = N3.frac (5799248837796628582092896085516064361046332814304165568247423391513029825967288890852889089167278575704698689249) (9283212821751732642133831850885878154480749375524260687709591065056860608256754073900252245494098269088419226899751540449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9283212821751732642133831850885878154480749375524260687709591065056860608256754073900252245494098269088419226899751540449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9283212821751732642133831850885878154480749375524260687709591065056860608256754073900252245494098269088419226899751540449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5799248837796628582092896085516064361046332814304165568247423391513029825967288890852889089167278575704698689249 : Int) * 9283212821751732642133831850885878154480749375524260687709591065056860608256754073900252245494098269088419226899751540449 = (5799248837796628582092896085516064361046332814304165568247423391513029825967288890852889089167278575704698689249 : Int) * 9283212821751732642133831850885878154480749375524260687709591065056860608256754073900252245494098269088419226899751540449 := rfl
  have hBridge19 : (q11EdgeS004G019082P08LogP4 * (q11EdgeS004G019082P08LogY ^ 2)) = q11EdgeS004G019082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P08LogY ^ 2) 4 q11EdgeS004G019082P08LogP4 q11EdgeS004G019082P08LogP5 q11EdgeS004G019082P08LogP4_exact hBridge19
theorem q11EdgeS004G019082P08LogP6_exact : (q11EdgeS004G019082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G019082P08LogP6 := by
  have hBridge1 : q11EdgeS004G019082P08LogP6 = N3.frac (130630952325286475954859409374564069257305669208326415299628263282555775383855542107558608572519706364134088721607627736832510882190401) (14495659145727133747811207558484111693592353984520498811906750143802407691899472954693737792625129139002071645076854071407877191271921642058781761) := rfl
  have hBridge2 : q11EdgeS004G019082P08LogP5 = N3.frac (5799248837796628582092896085516064361046332814304165568247423391513029825967288890852889089167278575704698689249) (9283212821751732642133831850885878154480749375524260687709591065056860608256754073900252245494098269088419226899751540449) := rfl
  have hBridge3 : q11EdgeS004G019082P08LogY = N3.frac (150084960207) (1249596587983) := rfl
  have hInt4 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (150084960207 : Int) * (150084960207 : Int) * (1561491632698755460008289 : Int) = (22525495280336773482849 : Int) * 1249596587983 * 1249596587983 := rfl
  have hBridge8 : (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) = N3.frac (22525495280336773482849) (1561491632698755460008289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P08LogY ^ 2) = (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) := pow_two q11EdgeS004G019082P08LogY
  have hBridge10 : (q11EdgeS004G019082P08LogY ^ 2) = N3.frac (22525495280336773482849) (1561491632698755460008289) := hBridge9.trans hBridge8
  have hInt11 : (9283212821751732642133831850885878154480749375524260687709591065056860608256754073900252245494098269088419226899751540449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14495659145727133747811207558484111693592353984520498811906750143802407691899472954693737792625129139002071645076854071407877191271921642058781761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5799248837796628582092896085516064361046332814304165568247423391513029825967288890852889089167278575704698689249 : Int) * (22525495280336773482849 : Int) * (14495659145727133747811207558484111693592353984520498811906750143802407691899472954693737792625129139002071645076854071407877191271921642058781761 : Int) = (130630952325286475954859409374564069257305669208326415299628263282555775383855542107558608572519706364134088721607627736832510882190401 : Int) * 9283212821751732642133831850885878154480749375524260687709591065056860608256754073900252245494098269088419226899751540449 * 1561491632698755460008289 := rfl
  have hBridge15 : (q11EdgeS004G019082P08LogP5 * (q11EdgeS004G019082P08LogY ^ 2)) = N3.frac (130630952325286475954859409374564069257305669208326415299628263282555775383855542107558608572519706364134088721607627736832510882190401) (14495659145727133747811207558484111693592353984520498811906750143802407691899472954693737792625129139002071645076854071407877191271921642058781761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14495659145727133747811207558484111693592353984520498811906750143802407691899472954693737792625129139002071645076854071407877191271921642058781761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14495659145727133747811207558484111693592353984520498811906750143802407691899472954693737792625129139002071645076854071407877191271921642058781761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130630952325286475954859409374564069257305669208326415299628263282555775383855542107558608572519706364134088721607627736832510882190401 : Int) * 14495659145727133747811207558484111693592353984520498811906750143802407691899472954693737792625129139002071645076854071407877191271921642058781761 = (130630952325286475954859409374564069257305669208326415299628263282555775383855542107558608572519706364134088721607627736832510882190401 : Int) * 14495659145727133747811207558484111693592353984520498811906750143802407691899472954693737792625129139002071645076854071407877191271921642058781761 := rfl
  have hBridge19 : (q11EdgeS004G019082P08LogP5 * (q11EdgeS004G019082P08LogY ^ 2)) = q11EdgeS004G019082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P08LogY ^ 2) 5 q11EdgeS004G019082P08LogP5 q11EdgeS004G019082P08LogP6 q11EdgeS004G019082P08LogP5_exact hBridge19
def q11EdgeS004G019082P08LogPositive : QI := ⟨((265398619943 : Rat) / 1099511627776), ((132699309975 : Rat) / 549755813888)⟩
theorem q11EdgeS004G019082P08LogPositive_exact : logPos q11EdgeS004G019082P08LogArgument q11EdgeS004G019082P08LogK = q11EdgeS004G019082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G019082P08LogArgument q11EdgeS004G019082P08LogK q11EdgeS004G019082P08LogDown q11EdgeS004G019082P08LogUp q11EdgeS004G019082P08LogY q11EdgeS004G019082P08LogH0 q11EdgeS004G019082P08LogP6 q11EdgeS004G019082P08LogPositive
    q11EdgeS004G019082P08LogDown_exact q11EdgeS004G019082P08LogUp_exact q11EdgeS004G019082P08LogY_exact q11EdgeS004G019082P08LogH0_exact q11EdgeS004G019082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P08LogDown = N3.frac (699840774095) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G019082P08LogUp = N3.frac (1399681548191) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G019082P08LogY = N3.frac (150084960207) (1249596587983) := rfl
  have hBridge7 : q11EdgeS004G019082P08LogH0 = N3.frac (513053306351799320348247840840545714233329514790691374039304464372443585982866868062294029471825324478246885940394395542804) (510576705196345295317360751798723298496441215653834337824027508578127333454121474064513873502175404799863057479486334724695) := rfl
  have hBridge8 : q11EdgeS004G019082P08LogP6 = N3.frac (130630952325286475954859409374564069257305669208326415299628263282555775383855542107558608572519706364134088721607627736832510882190401) (14495659145727133747811207558484111693592353984520498811906750143802407691899472954693737792625129139002071645076854071407877191271921642058781761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (699840774095 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699840774094 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G019082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1249596587983 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1249596587982 rfl
  have hInt15 : (0 : Int) * 1249596587983 ≤ (150084960207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150084960207 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G019082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (510576705196345295317360751798723298496441215653834337824027508578127333454121474064513873502175404799863057479486334724695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (638014908716955147110088502592404363776680177149164076996028935394360179667980283859826963147885260565890717612016331887453523650340185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (150084960207 : Int) * (513053306351799320348247840840545714233329514790691374039304464372443585982866868062294029471825324478246885940394395542804 : Int) * (638014908716955147110088502592404363776680177149164076996028935394360179667980283859826963147885260565890717612016331887453523650340185 : Int) = (77001585067879581337316422574726972952873653740479532806707163389295644829590956876908118610412589051972546913485760628927556505200428 : Int) * 1249596587983 * 510576705196345295317360751798723298496441215653834337824027508578127333454121474064513873502175404799863057479486334724695 := rfl
  have hBridge21 : (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogH0) = N3.frac (77001585067879581337316422574726972952873653740479532806707163389295644829590956876908118610412589051972546913485760628927556505200428) (638014908716955147110088502592404363776680177149164076996028935394360179667980283859826963147885260565890717612016331887453523650340185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (638014908716955147110088502592404363776680177149164076996028935394360179667980283859826963147885260565890717612016331887453523650340185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (638014908716955147110088502592404363776680177149164076996028935394360179667980283859826963147885260565890717612016331887453523650340185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (77001585067879581337316422574726972952873653740479532806707163389295644829590956876908118610412589051972546913485760628927556505200428 : Int) * (638014908716955147110088502592404363776680177149164076996028935394360179667980283859826963147885260565890717612016331887453523650340185 : Int) = (154003170135759162674632845149453945905747307480959065613414326778591289659181913753816237220825178103945093826971521257855113010400856 : Int) * 1 * 638014908716955147110088502592404363776680177149164076996028935394360179667980283859826963147885260565890717612016331887453523650340185 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogH0)) = N3.frac (154003170135759162674632845149453945905747307480959065613414326778591289659181913753816237220825178103945093826971521257855113010400856) (638014908716955147110088502592404363776680177149164076996028935394360179667980283859826963147885260565890717612016331887453523650340185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14495659145727133747811207558484111693592353984520498811906750143802407691899472954693737792625129139002071645076854071407877191271921642058781761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (18113726209065194904807176159528765896029677103153950113679880274061583245537895712421282290401219392681739257256548627438885175322482751868388316067232178063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (150084960207 : Int) * (130630952325286475954859409374564069257305669208326415299628263282555775383855542107558608572519706364134088721607627736832510882190401 : Int) * (18113726209065194904807176159528765896029677103153950113679880274061583245537895712421282290401219392681739257256548627438885175322482751868388316067232178063 : Int) = (19605741281543134863560336784260971092454713407167175233311663876654902745743989187449346681526909203384389357794688309950176863977440799082373007 : Int) * 1249596587983 * 14495659145727133747811207558484111693592353984520498811906750143802407691899472954693737792625129139002071645076854071407877191271921642058781761 := rfl
  have hBridge31 : (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogP6) = N3.frac (19605741281543134863560336784260971092454713407167175233311663876654902745743989187449346681526909203384389357794688309950176863977440799082373007) (18113726209065194904807176159528765896029677103153950113679880274061583245537895712421282290401219392681739257256548627438885175322482751868388316067232178063) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1249596587983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (150084960207 : Int) * (150084960207 : Int) * (1561491632698755460008289 : Int) = (22525495280336773482849 : Int) * 1249596587983 * 1249596587983 := rfl
  have hBridge36 : (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) = N3.frac (22525495280336773482849) (1561491632698755460008289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G019082P08LogY ^ 2) = (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogY) := pow_two q11EdgeS004G019082P08LogY
  have hBridge38 : (q11EdgeS004G019082P08LogY ^ 2) = N3.frac (22525495280336773482849) (1561491632698755460008289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1561491632698755460008289 - (22525495280336773482849 : Int) * 1) * (1561491632698755460008289 : Int) = (1538966137418418686525440 : Int) * 1 * 1561491632698755460008289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G019082P08LogY ^ 2)) = N3.frac (1538966137418418686525440) (1561491632698755460008289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (18113726209065194904807176159528765896029677103153950113679880274061583245537895712421282290401219392681739257256548627438885175322482751868388316067232178063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1561491632698755460008289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17852424357881771804350481614067706733805210057926948698573972844007619714049783309907894371189485556933515010339910561096414874911786144074621602318757396480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1538966137418418686525440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (19605741281543134863560336784260971092454713407167175233311663876654902745743989187449346681526909203384389357794688309950176863977440799082373007 : Int) * 1561491632698755460008289 * (17852424357881771804350481614067706733805210057926948698573972844007619714049783309907894371189485556933515010339910561096414874911786144074621602318757396480 : Int) = (19605741281543134863560336784260971092454713407167175233311663876654902745743989187449346681526909203384389357794688309950176863977440799082373007 : Int) * 18113726209065194904807176159528765896029677103153950113679880274061583245537895712421282290401219392681739257256548627438885175322482751868388316067232178063 * (1538966137418418686525440 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogP6) / ((1 : Rat) - (q11EdgeS004G019082P08LogY ^ 2))) = N3.frac (19605741281543134863560336784260971092454713407167175233311663876654902745743989187449346681526909203384389357794688309950176863977440799082373007) (17852424357881771804350481614067706733805210057926948698573972844007619714049783309907894371189485556933515010339910561096414874911786144074621602318757396480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17852424357881771804350481614067706733805210057926948698573972844007619714049783309907894371189485556933515010339910561096414874911786144074621602318757396480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8926212178940885902175240807033853366902605028963474349286986422003809857024891654953947185594742778466757505169955280548207437455893072037310801159378698240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (19605741281543134863560336784260971092454713407167175233311663876654902745743989187449346681526909203384389357794688309950176863977440799082373007 : Int) * (8926212178940885902175240807033853366902605028963474349286986422003809857024891654953947185594742778466757505169955280548207437455893072037310801159378698240 : Int) = (19605741281543134863560336784260971092454713407167175233311663876654902745743989187449346681526909203384389357794688309950176863977440799082373007 : Int) * 1 * 17852424357881771804350481614067706733805210057926948698573972844007619714049783309907894371189485556933515010339910561096414874911786144074621602318757396480 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogP6) / ((1 : Rat) - (q11EdgeS004G019082P08LogY ^ 2)))) = N3.frac (19605741281543134863560336784260971092454713407167175233311663876654902745743989187449346681526909203384389357794688309950176863977440799082373007) (8926212178940885902175240807033853366902605028963474349286986422003809857024891654953947185594742778466757505169955280548207437455893072037310801159378698240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G019082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G019082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G019082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G019082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1399681548191 : Int) * 549755813888 - (699840774095 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G019082P08LogUp - q11EdgeS004G019082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1399681548190 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (699840774095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1399681548190 : Int) = (1 : Int) * 1099511627776 * (699840774095 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G019082P08LogUp - q11EdgeS004G019082P08LogDown) / q11EdgeS004G019082P08LogDown) = N3.frac (1) (1399681548190) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (638014908716955147110088502592404363776680177149164076996028935394360179667980283859826963147885260565890717612016331887453523650340185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (8926212178940885902175240807033853366902605028963474349286986422003809857024891654953947185594742778466757505169955280548207437455893072037310801159378698240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((154003170135759162674632845149453945905747307480959065613414326778591289659181913753816237220825178103945093826971521257855113010400856 : Int) * 8926212178940885902175240807033853366902605028963474349286986422003809857024891654953947185594742778466757505169955280548207437455893072037310801159378698240 - (19605741281543134863560336784260971092454713407167175233311663876654902745743989187449346681526909203384389357794688309950176863977440799082373007 : Int) * 638014908716955147110088502592404363776680177149164076996028935394360179667980283859826963147885260565890717612016331887453523650340185) * (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 : Int) = (23700566389186421677172276893289610477934126889067970536835412008378774634239240130072919621934717439020457203790368480802229384579724641869657459308118074587 : Int) * 638014908716955147110088502592404363776680177149164076996028935394360179667980283859826963147885260565890717612016331887453523650340185 * 8926212178940885902175240807033853366902605028963474349286986422003809857024891654953947185594742778466757505169955280548207437455893072037310801159378698240 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogP6) / ((1 : Rat) - (q11EdgeS004G019082P08LogY ^ 2))))) = N3.frac (23700566389186421677172276893289610477934126889067970536835412008378774634239240130072919621934717439020457203790368480802229384579724641869657459308118074587) (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G019082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((23700566389186421677172276893289610477934126889067970536835412008378774634239240130072919621934717439020457203790368480802229384579724641869657459308118074587 : Int) * 1 + (0 : Int) * 98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640) * (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 : Int) = (23700566389186421677172276893289610477934126889067970536835412008378774634239240130072919621934717439020457203790368480802229384579724641869657459308118074587 : Int) * 98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogP6) / ((1 : Rat) - (q11EdgeS004G019082P08LogY ^ 2))))) + ((q11EdgeS004G019082P08LogK : Rat) * L2.lo)) = N3.frac (23700566389186421677172276893289610477934126889067970536835412008378774634239240130072919621934717439020457203790368480802229384579724641869657459308118074587) (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (638014908716955147110088502592404363776680177149164076996028935394360179667980283859826963147885260565890717612016331887453523650340185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8926212178940885902175240807033853366902605028963474349286986422003809857024891654953947185594742778466757505169955280548207437455893072037310801159378698240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((154003170135759162674632845149453945905747307480959065613414326778591289659181913753816237220825178103945093826971521257855113010400856 : Int) * 8926212178940885902175240807033853366902605028963474349286986422003809857024891654953947185594742778466757505169955280548207437455893072037310801159378698240 + (19605741281543134863560336784260971092454713407167175233311663876654902745743989187449346681526909203384389357794688309950176863977440799082373007 : Int) * 638014908716955147110088502592404363776680177149164076996028935394360179667980283859826963147885260565890717612016331887453523650340185) * (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 : Int) = (23700566389617747985366225860287937887187868253101974231793089863511631239525647990479287384058603066014049206264825046673712527398628532877161156887930280741 : Int) * 638014908716955147110088502592404363776680177149164076996028935394360179667980283859826963147885260565890717612016331887453523650340185 * 8926212178940885902175240807033853366902605028963474349286986422003809857024891654953947185594742778466757505169955280548207437455893072037310801159378698240 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogP6) / ((1 : Rat) - (q11EdgeS004G019082P08LogY ^ 2))))) = N3.frac (23700566389617747985366225860287937887187868253101974231793089863511631239525647990479287384058603066014049206264825046673712527398628532877161156887930280741) (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1399681548190 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((23700566389617747985366225860287937887187868253101974231793089863511631239525647990479287384058603066014049206264825046673712527398628532877161156887930280741 : Int) * 1399681548190 + (1 : Int) * 98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640) * (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 : Int) = (23700566389687898466449099400832877382363547944888944559045752806857192076629992920642965066171902354460491815050513087256204210267735600699194401914479778597 : Int) * 98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 * 1399681548190 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogP6) / ((1 : Rat) - (q11EdgeS004G019082P08LogY ^ 2))))) + ((q11EdgeS004G019082P08LogUp - q11EdgeS004G019082P08LogDown) / q11EdgeS004G019082P08LogDown)) = N3.frac (23700566389687898466449099400832877382363547944888944559045752806857192076629992920642965066171902354460491815050513087256204210267735600699194401914479778597) (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G019082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((23700566389687898466449099400832877382363547944888944559045752806857192076629992920642965066171902354460491815050513087256204210267735600699194401914479778597 : Int) * 1 + (0 : Int) * 98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640) * (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 : Int) = (23700566389687898466449099400832877382363547944888944559045752806857192076629992920642965066171902354460491815050513087256204210267735600699194401914479778597 : Int) * 98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogP6) / ((1 : Rat) - (q11EdgeS004G019082P08LogY ^ 2))))) + ((q11EdgeS004G019082P08LogUp - q11EdgeS004G019082P08LogDown) / q11EdgeS004G019082P08LogDown)) + ((q11EdgeS004G019082P08LogK : Rat) * L2.hi)) = N3.frac (23700566389687898466449099400832877382363547944888944559045752806857192076629992920642965066171902354460491815050513087256204210267735600699194401914479778597) (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (265398619943 : Int) * 98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 ≤ (23700566389186421677172276893289610477934126889067970536835412008378774634239240130072919621934717439020457203790368480802229384579724641869657459308118074587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85106278617954616485747108551207706536761267853004858191067856692195659567193678039361831891425905987711395027987326752884163863919046748074686974073075924992 rfl
  have hInt114 : (23700566389186421677172276893289610477934126889067970536835412008378774634239240130072919621934717439020457203790368480802229384579724641869657459308118074587 : Int) * 1099511627776 < ((265398619943 : Int)+1) * 98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13082055350395128438180540326164680499167387465593359651088993949846248860080130165131587150116264575422937528882181333146117948095777044335731838680089755647 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogP6) / ((1 : Rat) - (q11EdgeS004G019082P08LogY ^ 2))))) + ((q11EdgeS004G019082P08LogK : Rat) * L2.lo))) = N3.frac (265398619943) 1099511627776 := root129_rdn_cert (265398619943 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((265398619950 : Int)-1) * 98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 < (23700566389687898466449099400832877382363547944888944559045752806857192076629992920642965066171902354460491815050513087256204210267735600699194401914479778597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47355835677497404080112648124994753912197043143717339932835098927431514813235918151921542645558253353326374522127054054253261462220787467059219286618288422911 rfl
  have hInt118 : (23700566389687898466449099400832877382363547944888944559045752806857192076629992920642965066171902354460491815050513087256204210267735600699194401914479778597 : Int) * 1099511627776 ≤ (265398619950 : Int) * 98188333968349744923927648877372387035928655318598217842156850642041908427273808204493419041542170563134332556869508086030281812014823792410418812753165680640 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50832498290852340843815000752377633123731612174880877909321751714610393614037890052571876395983917209807958034742454031777020349794036325351199526134877257728 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogP6) / ((1 : Rat) - (q11EdgeS004G019082P08LogY ^ 2))))) + ((q11EdgeS004G019082P08LogUp - q11EdgeS004G019082P08LogDown) / q11EdgeS004G019082P08LogDown)) + ((q11EdgeS004G019082P08LogK : Rat) * L2.hi))) = N3.frac (265398619950) 1099511627776 := root129_rup_cert (265398619950 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G019082P08LogPositive.lo = N3.frac (265398619943) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G019082P08LogPositive.hi = N3.frac (132699309975) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (265398619943 : Int) * 1099511627776 = (265398619943 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogP6) / ((1 : Rat) - (q11EdgeS004G019082P08LogY ^ 2))))) + ((q11EdgeS004G019082P08LogK : Rat) * L2.lo))) = q11EdgeS004G019082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (265398619950 : Int) * 549755813888 = (132699309975 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082P08LogY * q11EdgeS004G019082P08LogP6) / ((1 : Rat) - (q11EdgeS004G019082P08LogY ^ 2))))) + ((q11EdgeS004G019082P08LogUp - q11EdgeS004G019082P08LogDown) / q11EdgeS004G019082P08LogDown)) + ((q11EdgeS004G019082P08LogK : Rat) * L2.hi))) = q11EdgeS004G019082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G019082P08LogValue : QI := ⟨((265398619943 : Rat) / 1099511627776), ((132699309975 : Rat) / 549755813888)⟩
theorem q11EdgeS004G019082P08LogValue_exact : logI q11EdgeS004G019082P08LogArgument = q11EdgeS004G019082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G019082P08LogArgument q11EdgeS004G019082P08LogK q11EdgeS004G019082P08LogPositive q11EdgeS004G019082P08LogValue q11EdgeS004G019082P08LogK_exact q11EdgeS004G019082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P08LogArgument = N3.frac (66885159647980774840021852757228659556801) (52541244723610238664621815283570025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (52541244723610238664621815283570025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52541244723610238664621815283570024999999 rfl
  have hInt7 : (0 : Int) * 52541244723610238664621815283570025000000 < (66885159647980774840021852757228659556801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66885159647980774840021852757228659556800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G019082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082P08LogPositive.lo = N3.frac (265398619943) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G019082P08LogPositive.hi = N3.frac (132699309975) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G019082P08LogValue.lo = N3.frac (265398619943) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G019082P08LogValue.hi = N3.frac (132699309975) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (265398619943 : Int) * 1099511627776 = (265398619943 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G019082P08LogPositive.lo = q11EdgeS004G019082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (132699309975 : Int) * 549755813888 = (132699309975 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G019082P08LogPositive.hi = q11EdgeS004G019082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G019082P08AtanMagnitude : Rat := ((190367877625071501599 : Rat) / 175057792790000000000)
def q11EdgeS004G019082P08AtanReduced : Rat := ((175057792790000000000 : Rat) / 190367877625071501599)
def q11EdgeS004G019082P08AtanRatio : Rat := ((129127538284785495203 : Rat) / 1286644888870286006396)
def q11EdgeS004G019082P08AtanDown : Rat := ((110346864965 : Rat) / 1099511627776)
def q11EdgeS004G019082P08AtanUp : Rat := ((55173432483 : Rat) / 549755813888)
def q11EdgeS004G019082P08AtanIndex : Nat := 3
theorem q11EdgeS004G019082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G019082P08AtanArgument = q11EdgeS004G019082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G019082P08AtanArgument = N3.frac (190367877625071501599) (175057792790000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (0 : Int) * 175057792790000000000 ≤ (190367877625071501599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190367877625071501599 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G019082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G019082P08AtanMagnitude = N3.frac (190367877625071501599) (175057792790000000000) := rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (190367877625071501599 : Int) * 175057792790000000000 = (190367877625071501599 : Int) * 175057792790000000000 := rfl
  have hBridge11 : q11EdgeS004G019082P08AtanArgument = q11EdgeS004G019082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G019082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G019082P08AtanMagnitude = q11EdgeS004G019082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G019082P08AtanMagnitude = N3.frac (190367877625071501599) (175057792790000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (1 : Int) * 175057792790000000000 < (190367877625071501599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15310084835071501598 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G019082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (190367877625071501599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (190367877625071501599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175057792790000000000 * (190367877625071501599 : Int) = (175057792790000000000 : Int) * 1 * (190367877625071501599 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G019082P08AtanMagnitude) = N3.frac (175057792790000000000) (190367877625071501599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G019082P08AtanReduced = N3.frac (175057792790000000000) (190367877625071501599) := rfl
  have hInt14 : (190367877625071501599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (190367877625071501599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175057792790000000000 : Int) * 190367877625071501599 = (175057792790000000000 : Int) * 190367877625071501599 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G019082P08AtanMagnitude) = q11EdgeS004G019082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G019082P08AtanIndex_exact : atIdx q11EdgeS004G019082P08AtanReduced = q11EdgeS004G019082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G019082P08AtanReduced = N3.frac (175057792790000000000) (190367877625071501599) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (190367877625071501599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190367877625071501598 rfl
  have hInt12 : (1 : Int) * 190367877625071501599 ≤ (175057792790000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1210094464694928498401 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (190367877625071501599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190367877625071501598 rfl
  have hInt24 : (3 : Int) * 190367877625071501599 ≤ (175057792790000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 829358709444785495203 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (190367877625071501599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190367877625071501598 rfl
  have hInt36 : (5 : Int) * 190367877625071501599 ≤ (175057792790000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 448622954194642492005 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G019082P08AtanIndex]
theorem q11EdgeS004G019082P08AtanRatio_exact : (q11EdgeS004G019082P08AtanReduced - (q11EdgeS004G019082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G019082P08AtanReduced * ((q11EdgeS004G019082P08AtanIndex : Rat) / 4)) = q11EdgeS004G019082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G019082P08AtanReduced = N3.frac (175057792790000000000) (190367877625071501599) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G019082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G019082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G019082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G019082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (190367877625071501599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (761471510500286006396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175057792790000000000 : Int) * 4 - (3 : Int) * 190367877625071501599) * (761471510500286006396 : Int) = (129127538284785495203 : Int) * 190367877625071501599 * 4 := rfl
  have hBridge16 : (q11EdgeS004G019082P08AtanReduced - ((q11EdgeS004G019082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (129127538284785495203) (761471510500286006396) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (190367877625071501599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (190367877625071501599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175057792790000000000 : Int) * (3 : Int) * (190367877625071501599 : Int) = (131293344592500000000 : Int) * 190367877625071501599 * 4 := rfl
  have hBridge22 : (q11EdgeS004G019082P08AtanReduced * ((q11EdgeS004G019082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (131293344592500000000) (190367877625071501599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (190367877625071501599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (190367877625071501599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 190367877625071501599 + (131293344592500000000 : Int) * 1) * (190367877625071501599 : Int) = (321661222217571501599 : Int) * 1 * 190367877625071501599 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G019082P08AtanReduced * ((q11EdgeS004G019082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (321661222217571501599) (190367877625071501599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (761471510500286006396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (190367877625071501599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1286644888870286006396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (321661222217571501599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (129127538284785495203 : Int) * 190367877625071501599 * (1286644888870286006396 : Int) = (129127538284785495203 : Int) * 761471510500286006396 * (321661222217571501599 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082P08AtanReduced - ((q11EdgeS004G019082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082P08AtanReduced * ((q11EdgeS004G019082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (129127538284785495203) (1286644888870286006396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G019082P08AtanRatio = N3.frac (129127538284785495203) (1286644888870286006396) := rfl
  have hInt35 : (1286644888870286006396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1286644888870286006396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (129127538284785495203 : Int) * 1286644888870286006396 = (129127538284785495203 : Int) * 1286644888870286006396 := rfl
  have hBridge38 : ((q11EdgeS004G019082P08AtanReduced - ((q11EdgeS004G019082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082P08AtanReduced * ((q11EdgeS004G019082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G019082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G019082P08AtanDown_exact : rdn q11EdgeS004G019082P08AtanRatio = q11EdgeS004G019082P08AtanDown := by
  have hBridge1 : q11EdgeS004G019082P08AtanRatio = N3.frac (129127538284785495203) (1286644888870286006396) := rfl
  have hInt2 : 0 < (1286644888870286006396 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (110346864965 : Int) * 1286644888870286006396 ≤ (129127538284785495203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135377536936231242388 rfl
  have hInt4 : (129127538284785495203 : Int) * 1099511627776 < ((110346864965 : Int)+1) * 1286644888870286006396 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151267351934054764007 rfl
  have hBridge5 : (rdn q11EdgeS004G019082P08AtanRatio) = N3.frac (110346864965) 1099511627776 := root129_rdn_cert (110346864965 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082P08AtanDown = N3.frac (110346864965) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110346864965 : Int) * 1099511627776 = (110346864965 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G019082P08AtanRatio) = q11EdgeS004G019082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G019082P08AtanUp_exact : rup q11EdgeS004G019082P08AtanRatio = q11EdgeS004G019082P08AtanUp := by
  have hBridge1 : q11EdgeS004G019082P08AtanRatio = N3.frac (129127538284785495203) (1286644888870286006396) := rfl
  have hInt2 : 0 < (1286644888870286006396 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((110346864966 : Int)-1) * 1286644888870286006396 < (129127538284785495203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135377536936231242387 rfl
  have hInt4 : (129127538284785495203 : Int) * 1099511627776 ≤ (110346864966 : Int) * 1286644888870286006396 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1151267351934054764008 rfl
  have hBridge5 : (rup q11EdgeS004G019082P08AtanRatio) = N3.frac (110346864966) 1099511627776 := root129_rup_cert (110346864966 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082P08AtanUp = N3.frac (55173432483) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110346864966 : Int) * 549755813888 = (55173432483 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G019082P08AtanRatio) = q11EdgeS004G019082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G019082P08AtanH0 : Rat := ((1783527205099164691564391960166568485279294260650121120076026883652891688720059420757158166972448980601990756462596089377593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G019082P08AtanH1 : Rat := ((490452465711387355332547337693625329584826374863921284905816681694252520448436969397928462591410271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G019082P08AtanH2 : Rat := ((1215684498088493282245877091859072356000346779888262166799727091998233110893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G019082P08AtanH3 : Rat := ((143564531915761496248009345418392215455470527342799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G019082P08AtanH4 : Rat := ((13188596140292485421706911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G019082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082P08AtanP1 : Rat := ((12176430607603944451225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G019082P08AtanP2 : Rat := ((148265462341794163851012566187315466404000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G019082P08AtanP3 : Rat := ((1805344113709172455299078178533748857232730667410448456610182015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G019082P08AtanP4 : Rat := ((21982647323425983341371405029748637581442832549567514413701563047855786835549005000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G019082P08AtanP5 : Rat := ((267670179705127069531166126154835601212829707201145629867767492563321676662308581728488676352415071926259765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G019082P08AtanP6 : Rat := ((3259267368904357404054818459240255979756037274397453334931150787329470756909541396412495328624084155759301812506820342192187744140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G019082P08AtanH6_exact : hsum (-q11EdgeS004G019082P08AtanDown ^ 2) 6 0 = q11EdgeS004G019082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G019082P08AtanDown = N3.frac (110346864965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110346864965 : Int) * (110346864965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12176430607603944451225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P08AtanDown ^ 2) = (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) := pow_two q11EdgeS004G019082P08AtanDown
  have hBridge8 : (q11EdgeS004G019082P08AtanDown ^ 2) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P08AtanDown ^ 2)) = N3.frac (-12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G019082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G019082P08AtanH5_exact : hsum (-q11EdgeS004G019082P08AtanDown ^ 2) 5 1 = q11EdgeS004G019082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G019082P08AtanDown = N3.frac (110346864965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110346864965 : Int) * (110346864965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12176430607603944451225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P08AtanDown ^ 2) = (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) := pow_two q11EdgeS004G019082P08AtanDown
  have hBridge8 : (q11EdgeS004G019082P08AtanDown ^ 2) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P08AtanDown ^ 2)) = N3.frac (-12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12176430607603944451225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P08AtanDown ^ 2)) * q11EdgeS004G019082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082P08AtanDown ^ 2)) * q11EdgeS004G019082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082P08AtanDown ^ 2)) * q11EdgeS004G019082P08AtanH6)) = q11EdgeS004G019082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P08AtanDown ^ 2) 5 0 q11EdgeS004G019082P08AtanH6 q11EdgeS004G019082P08AtanH5 q11EdgeS004G019082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c686a070071ad21a : q11EdgeS004G019082P08AtanH4 = N3.frac (13188596140292485421706911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G019082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P08AtanH4_exact : hsum (-q11EdgeS004G019082P08AtanDown ^ 2) 4 2 = q11EdgeS004G019082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G019082P08AtanDown = N3.frac (110346864965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110346864965 : Int) * (110346864965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12176430607603944451225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P08AtanDown ^ 2) = (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) := pow_two q11EdgeS004G019082P08AtanDown
  have hBridge8 : (q11EdgeS004G019082P08AtanDown ^ 2) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P08AtanDown ^ 2)) = N3.frac (-12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P08AtanH4 = N3.frac (13188596140292485421706911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c686a070071ad21a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12176430607603944451225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12176430607603944451225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P08AtanDown ^ 2)) * q11EdgeS004G019082P08AtanH5) = N3.frac (-12176430607603944451225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12176430607603944451225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13188596140292485421706911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082P08AtanDown ^ 2)) * q11EdgeS004G019082P08AtanH5)) = N3.frac (13188596140292485421706911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13188596140292485421706911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13188596140292485421706911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082P08AtanDown ^ 2)) * q11EdgeS004G019082P08AtanH5)) = q11EdgeS004G019082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P08AtanDown ^ 2) 4 1 q11EdgeS004G019082P08AtanH5 q11EdgeS004G019082P08AtanH4 q11EdgeS004G019082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d225eb743b0c164e : q11EdgeS004G019082P08AtanH3 = N3.frac (143564531915761496248009345418392215455470527342799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G019082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P08AtanH3_exact : hsum (-q11EdgeS004G019082P08AtanDown ^ 2) 3 3 = q11EdgeS004G019082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G019082P08AtanDown = N3.frac (110346864965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110346864965 : Int) * (110346864965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12176430607603944451225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P08AtanDown ^ 2) = (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) := pow_two q11EdgeS004G019082P08AtanDown
  have hBridge8 : (q11EdgeS004G019082P08AtanDown ^ 2) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P08AtanDown ^ 2)) = N3.frac (-12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P08AtanH3 = N3.frac (143564531915761496248009345418392215455470527342799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d225eb743b0c164e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P08AtanH4 = N3.frac (13188596140292485421706911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c686a070071ad21a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12176430607603944451225 : Int) * (13188596140292485421706911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-160590025713984664879350431502829070066684915975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P08AtanDown ^ 2)) * q11EdgeS004G019082P08AtanH4) = N3.frac (-160590025713984664879350431502829070066684915975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-160590025713984664879350431502829070066684915975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143564531915761496248009345418392215455470527342799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082P08AtanDown ^ 2)) * q11EdgeS004G019082P08AtanH4)) = N3.frac (143564531915761496248009345418392215455470527342799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143564531915761496248009345418392215455470527342799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143564531915761496248009345418392215455470527342799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082P08AtanDown ^ 2)) * q11EdgeS004G019082P08AtanH4)) = q11EdgeS004G019082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P08AtanDown ^ 2) 3 2 q11EdgeS004G019082P08AtanH4 q11EdgeS004G019082P08AtanH3 q11EdgeS004G019082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9a2657d0bffeec62 : q11EdgeS004G019082P08AtanH2 = N3.frac (1215684498088493282245877091859072356000346779888262166799727091998233110893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G019082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P08AtanH2_exact : hsum (-q11EdgeS004G019082P08AtanDown ^ 2) 2 4 = q11EdgeS004G019082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G019082P08AtanDown = N3.frac (110346864965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110346864965 : Int) * (110346864965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12176430607603944451225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P08AtanDown ^ 2) = (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) := pow_two q11EdgeS004G019082P08AtanDown
  have hBridge8 : (q11EdgeS004G019082P08AtanDown ^ 2) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P08AtanDown ^ 2)) = N3.frac (-12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P08AtanH2 = N3.frac (1215684498088493282245877091859072356000346779888262166799727091998233110893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a2657d0bffeec62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P08AtanH3 = N3.frac (143564531915761496248009345418392215455470527342799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d225eb743b0c164e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12176430607603944451225 : Int) * (143564531915761496248009345418392215455470527342799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1748103560585411631069615231154035093619912129308354235709201099510478775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P08AtanDown ^ 2)) * q11EdgeS004G019082P08AtanH3) = N3.frac (-1748103560585411631069615231154035093619912129308354235709201099510478775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1748103560585411631069615231154035093619912129308354235709201099510478775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215684498088493282245877091859072356000346779888262166799727091998233110893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082P08AtanDown ^ 2)) * q11EdgeS004G019082P08AtanH3)) = N3.frac (1215684498088493282245877091859072356000346779888262166799727091998233110893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215684498088493282245877091859072356000346779888262166799727091998233110893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215684498088493282245877091859072356000346779888262166799727091998233110893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082P08AtanDown ^ 2)) * q11EdgeS004G019082P08AtanH3)) = q11EdgeS004G019082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P08AtanDown ^ 2) 2 3 q11EdgeS004G019082P08AtanH3 q11EdgeS004G019082P08AtanH2 q11EdgeS004G019082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7be460f7060156eb : q11EdgeS004G019082P08AtanH1 = N3.frac (490452465711387355332547337693625329584826374863921284905816681694252520448436969397928462591410271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G019082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P08AtanH1_exact : hsum (-q11EdgeS004G019082P08AtanDown ^ 2) 1 5 = q11EdgeS004G019082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G019082P08AtanDown = N3.frac (110346864965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110346864965 : Int) * (110346864965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12176430607603944451225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P08AtanDown ^ 2) = (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) := pow_two q11EdgeS004G019082P08AtanDown
  have hBridge8 : (q11EdgeS004G019082P08AtanDown ^ 2) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P08AtanDown ^ 2)) = N3.frac (-12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P08AtanH1 = N3.frac (490452465711387355332547337693625329584826374863921284905816681694252520448436969397928462591410271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7be460f7060156eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P08AtanH2 = N3.frac (1215684498088493282245877091859072356000346779888262166799727091998233110893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a2657d0bffeec62
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12176430607603944451225 : Int) * (1215684498088493282245877091859072356000346779888262166799727091998233110893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2960539586342873700702676431541208888398369800465504951949929712680236206890997657375779490938785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P08AtanDown ^ 2)) * q11EdgeS004G019082P08AtanH2) = N3.frac (-2960539586342873700702676431541208888398369800465504951949929712680236206890997657375779490938785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2960539586342873700702676431541208888398369800465504951949929712680236206890997657375779490938785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (490452465711387355332547337693625329584826374863921284905816681694252520448436969397928462591410271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082P08AtanDown ^ 2)) * q11EdgeS004G019082P08AtanH2)) = N3.frac (490452465711387355332547337693625329584826374863921284905816681694252520448436969397928462591410271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (490452465711387355332547337693625329584826374863921284905816681694252520448436969397928462591410271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (490452465711387355332547337693625329584826374863921284905816681694252520448436969397928462591410271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082P08AtanDown ^ 2)) * q11EdgeS004G019082P08AtanH2)) = q11EdgeS004G019082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P08AtanDown ^ 2) 1 4 q11EdgeS004G019082P08AtanH2 q11EdgeS004G019082P08AtanH1 q11EdgeS004G019082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e6b7cb23ecc3f265 : q11EdgeS004G019082P08AtanH0 = N3.frac (1783527205099164691564391960166568485279294260650121120076026883652891688720059420757158166972448980601990756462596089377593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G019082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P08AtanH0_exact : hsum (-q11EdgeS004G019082P08AtanDown ^ 2) 0 6 = q11EdgeS004G019082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G019082P08AtanDown = N3.frac (110346864965) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110346864965 : Int) * (110346864965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12176430607603944451225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P08AtanDown ^ 2) = (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) := pow_two q11EdgeS004G019082P08AtanDown
  have hBridge8 : (q11EdgeS004G019082P08AtanDown ^ 2) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P08AtanDown ^ 2)) = N3.frac (-12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P08AtanH0 = N3.frac (1783527205099164691564391960166568485279294260650121120076026883652891688720059420757158166972448980601990756462596089377593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6b7cb23ecc3f265
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P08AtanH1 = N3.frac (490452465711387355332547337693625329584826374863921284905816681694252520448436969397928462591410271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7be460f7060156eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12176430607603944451225 : Int) * (490452465711387355332547337693625329584826374863921284905816681694252520448436969397928462591410271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-5971960415062961067160026031518743631191853780530774315620050429777113337611527121186062850686536583090141714517923531975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P08AtanDown ^ 2)) * q11EdgeS004G019082P08AtanH1) = N3.frac (-5971960415062961067160026031518743631191853780530774315620050429777113337611527121186062850686536583090141714517923531975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-5971960415062961067160026031518743631191853780530774315620050429777113337611527121186062850686536583090141714517923531975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1783527205099164691564391960166568485279294260650121120076026883652891688720059420757158166972448980601990756462596089377593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082P08AtanDown ^ 2)) * q11EdgeS004G019082P08AtanH1)) = N3.frac (1783527205099164691564391960166568485279294260650121120076026883652891688720059420757158166972448980601990756462596089377593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1783527205099164691564391960166568485279294260650121120076026883652891688720059420757158166972448980601990756462596089377593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1783527205099164691564391960166568485279294260650121120076026883652891688720059420757158166972448980601990756462596089377593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082P08AtanDown ^ 2)) * q11EdgeS004G019082P08AtanH1)) = q11EdgeS004G019082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P08AtanDown ^ 2) 0 5 q11EdgeS004G019082P08AtanH1 q11EdgeS004G019082P08AtanH0 q11EdgeS004G019082P08AtanH1_exact hBridge33
theorem q11EdgeS004G019082P08AtanP0_exact : (q11EdgeS004G019082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G019082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G019082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_262b74918df4b0be : q11EdgeS004G019082P08AtanP1 = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G019082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P08AtanP1_exact : (q11EdgeS004G019082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G019082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G019082P08AtanP1 = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_262b74918df4b0be
  have hBridge2 : q11EdgeS004G019082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082P08AtanDown = N3.frac (110346864965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110346864965 : Int) * (110346864965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12176430607603944451225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P08AtanDown ^ 2) = (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) := pow_two q11EdgeS004G019082P08AtanDown
  have hBridge10 : (q11EdgeS004G019082P08AtanDown ^ 2) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12176430607603944451225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12176430607603944451225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P08AtanP0 * (q11EdgeS004G019082P08AtanDown ^ 2)) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12176430607603944451225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12176430607603944451225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P08AtanP0 * (q11EdgeS004G019082P08AtanDown ^ 2)) = q11EdgeS004G019082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P08AtanDown ^ 2) 0 q11EdgeS004G019082P08AtanP0 q11EdgeS004G019082P08AtanP1 q11EdgeS004G019082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dbdb59c15c654bce : q11EdgeS004G019082P08AtanP2 = N3.frac (148265462341794163851012566187315466404000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G019082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P08AtanP2_exact : (q11EdgeS004G019082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G019082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G019082P08AtanP2 = N3.frac (148265462341794163851012566187315466404000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dbdb59c15c654bce
  have hBridge2 : q11EdgeS004G019082P08AtanP1 = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_262b74918df4b0be
  have hBridge3 : q11EdgeS004G019082P08AtanDown = N3.frac (110346864965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110346864965 : Int) * (110346864965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12176430607603944451225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P08AtanDown ^ 2) = (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) := pow_two q11EdgeS004G019082P08AtanDown
  have hBridge10 : (q11EdgeS004G019082P08AtanDown ^ 2) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12176430607603944451225 : Int) * (12176430607603944451225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (148265462341794163851012566187315466404000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P08AtanP1 * (q11EdgeS004G019082P08AtanDown ^ 2)) = N3.frac (148265462341794163851012566187315466404000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148265462341794163851012566187315466404000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (148265462341794163851012566187315466404000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P08AtanP1 * (q11EdgeS004G019082P08AtanDown ^ 2)) = q11EdgeS004G019082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P08AtanDown ^ 2) 1 q11EdgeS004G019082P08AtanP1 q11EdgeS004G019082P08AtanP2 q11EdgeS004G019082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_451f2fbb5096bba2 : q11EdgeS004G019082P08AtanP3 = N3.frac (1805344113709172455299078178533748857232730667410448456610182015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G019082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P08AtanP3_exact : (q11EdgeS004G019082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G019082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G019082P08AtanP3 = N3.frac (1805344113709172455299078178533748857232730667410448456610182015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_451f2fbb5096bba2
  have hBridge2 : q11EdgeS004G019082P08AtanP2 = N3.frac (148265462341794163851012566187315466404000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dbdb59c15c654bce
  have hBridge3 : q11EdgeS004G019082P08AtanDown = N3.frac (110346864965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110346864965 : Int) * (110346864965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12176430607603944451225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P08AtanDown ^ 2) = (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) := pow_two q11EdgeS004G019082P08AtanDown
  have hBridge10 : (q11EdgeS004G019082P08AtanDown ^ 2) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (148265462341794163851012566187315466404000625 : Int) * (12176430607603944451225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1805344113709172455299078178533748857232730667410448456610182015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P08AtanP2 * (q11EdgeS004G019082P08AtanDown ^ 2)) = N3.frac (1805344113709172455299078178533748857232730667410448456610182015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1805344113709172455299078178533748857232730667410448456610182015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1805344113709172455299078178533748857232730667410448456610182015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P08AtanP2 * (q11EdgeS004G019082P08AtanDown ^ 2)) = q11EdgeS004G019082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P08AtanDown ^ 2) 2 q11EdgeS004G019082P08AtanP2 q11EdgeS004G019082P08AtanP3 q11EdgeS004G019082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd67532f9cd994a4 : q11EdgeS004G019082P08AtanP4 = N3.frac (21982647323425983341371405029748637581442832549567514413701563047855786835549005000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G019082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P08AtanP4_exact : (q11EdgeS004G019082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G019082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G019082P08AtanP4 = N3.frac (21982647323425983341371405029748637581442832549567514413701563047855786835549005000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd67532f9cd994a4
  have hBridge2 : q11EdgeS004G019082P08AtanP3 = N3.frac (1805344113709172455299078178533748857232730667410448456610182015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_451f2fbb5096bba2
  have hBridge3 : q11EdgeS004G019082P08AtanDown = N3.frac (110346864965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110346864965 : Int) * (110346864965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12176430607603944451225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P08AtanDown ^ 2) = (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) := pow_two q11EdgeS004G019082P08AtanDown
  have hBridge10 : (q11EdgeS004G019082P08AtanDown ^ 2) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1805344113709172455299078178533748857232730667410448456610182015625 : Int) * (12176430607603944451225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (21982647323425983341371405029748637581442832549567514413701563047855786835549005000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P08AtanP3 * (q11EdgeS004G019082P08AtanDown ^ 2)) = N3.frac (21982647323425983341371405029748637581442832549567514413701563047855786835549005000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21982647323425983341371405029748637581442832549567514413701563047855786835549005000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (21982647323425983341371405029748637581442832549567514413701563047855786835549005000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P08AtanP3 * (q11EdgeS004G019082P08AtanDown ^ 2)) = q11EdgeS004G019082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P08AtanDown ^ 2) 3 q11EdgeS004G019082P08AtanP3 q11EdgeS004G019082P08AtanP4 q11EdgeS004G019082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2c9da999e0519910 : q11EdgeS004G019082P08AtanP5 = N3.frac (267670179705127069531166126154835601212829707201145629867767492563321676662308581728488676352415071926259765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G019082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P08AtanP5_exact : (q11EdgeS004G019082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G019082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G019082P08AtanP5 = N3.frac (267670179705127069531166126154835601212829707201145629867767492563321676662308581728488676352415071926259765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c9da999e0519910
  have hBridge2 : q11EdgeS004G019082P08AtanP4 = N3.frac (21982647323425983341371405029748637581442832549567514413701563047855786835549005000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd67532f9cd994a4
  have hBridge3 : q11EdgeS004G019082P08AtanDown = N3.frac (110346864965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110346864965 : Int) * (110346864965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12176430607603944451225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P08AtanDown ^ 2) = (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) := pow_two q11EdgeS004G019082P08AtanDown
  have hBridge10 : (q11EdgeS004G019082P08AtanDown ^ 2) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21982647323425983341371405029748637581442832549567514413701563047855786835549005000390625 : Int) * (12176430607603944451225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (267670179705127069531166126154835601212829707201145629867767492563321676662308581728488676352415071926259765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P08AtanP4 * (q11EdgeS004G019082P08AtanDown ^ 2)) = N3.frac (267670179705127069531166126154835601212829707201145629867767492563321676662308581728488676352415071926259765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (267670179705127069531166126154835601212829707201145629867767492563321676662308581728488676352415071926259765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (267670179705127069531166126154835601212829707201145629867767492563321676662308581728488676352415071926259765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P08AtanP4 * (q11EdgeS004G019082P08AtanDown ^ 2)) = q11EdgeS004G019082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P08AtanDown ^ 2) 4 q11EdgeS004G019082P08AtanP4 q11EdgeS004G019082P08AtanP5 q11EdgeS004G019082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8815feedd69c082b : q11EdgeS004G019082P08AtanP6 = N3.frac (3259267368904357404054818459240255979756037274397453334931150787329470756909541396412495328624084155759301812506820342192187744140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G019082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P08AtanP6_exact : (q11EdgeS004G019082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G019082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G019082P08AtanP6 = N3.frac (3259267368904357404054818459240255979756037274397453334931150787329470756909541396412495328624084155759301812506820342192187744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8815feedd69c082b
  have hBridge2 : q11EdgeS004G019082P08AtanP5 = N3.frac (267670179705127069531166126154835601212829707201145629867767492563321676662308581728488676352415071926259765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c9da999e0519910
  have hBridge3 : q11EdgeS004G019082P08AtanDown = N3.frac (110346864965) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110346864965 : Int) * (110346864965 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12176430607603944451225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P08AtanDown ^ 2) = (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanDown) := pow_two q11EdgeS004G019082P08AtanDown
  have hBridge10 : (q11EdgeS004G019082P08AtanDown ^ 2) = N3.frac (12176430607603944451225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (267670179705127069531166126154835601212829707201145629867767492563321676662308581728488676352415071926259765625 : Int) * (12176430607603944451225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3259267368904357404054818459240255979756037274397453334931150787329470756909541396412495328624084155759301812506820342192187744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P08AtanP5 * (q11EdgeS004G019082P08AtanDown ^ 2)) = N3.frac (3259267368904357404054818459240255979756037274397453334931150787329470756909541396412495328624084155759301812506820342192187744140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3259267368904357404054818459240255979756037274397453334931150787329470756909541396412495328624084155759301812506820342192187744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3259267368904357404054818459240255979756037274397453334931150787329470756909541396412495328624084155759301812506820342192187744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P08AtanP5 * (q11EdgeS004G019082P08AtanDown ^ 2)) = q11EdgeS004G019082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P08AtanDown ^ 2) 5 q11EdgeS004G019082P08AtanP5 q11EdgeS004G019082P08AtanP6 q11EdgeS004G019082P08AtanP5_exact hBridge19
def q11EdgeS004G019082P08AtanSeries : QI := ⟨((3093020103209969980713022607523906169424363903934459329719249520972602171151711736165190204811221267523711180363652462084136109476354918377560026754289892856935 : Rat) / (9009 * 2 ^ 520)), ((3093020103238592288214449851009943933171997951384911430467721605285449213947289787140230045601078455126458575439256504544557116357503784646704465250962405583769 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G019082P08AtanShifted : QI := ⟨((10963283039091511844019943252495978587969716681781614307585859028924745579327305815497159926931018360296589411605548331585336244474415396318744743523871798837639876378809075859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10963283039105160023804884794428130427802389763942523119391423077511754323572928169826717879840236161051867743827992658226092965072546476848040023261161817085667553776745576301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G019082P08AtanPositive : QI := ⟨((12198089939355336906168083833437268029127043049989403438496359249160862830611773482781888067859651190434809082169860436184136250387185618559063748717453127057817365955400435859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((12198089939368985086026750315335760724227088197097111852207722618229876501578533266949391194198393273852445865046714939204323816328579670787664124115297849070888635115968657261 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G019082P08AtanValue : QI := ⟨((454796630933 : Rat) / 549755813888), ((227398315467 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_1fd73a3540c0dcd1 : q11EdgeS004G019082P08AtanSeries.lo = N3.frac (3093020103209969980713022607523906169424363903934459329719249520972602171151711736165190204811221267523711180363652462084136109476354918377560026754289892856935) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a10ba13c5304cf6 : q11EdgeS004G019082P08AtanSeries.hi = N3.frac (3093020103238592288214449851009943933171997951384911430467721605285449213947289787140230045601078455126458575439256504544557116357503784646704465250962405583769) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P08AtanSeries_exact : atser q11EdgeS004G019082P08AtanRatio = q11EdgeS004G019082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G019082P08AtanRatio q11EdgeS004G019082P08AtanDown q11EdgeS004G019082P08AtanUp q11EdgeS004G019082P08AtanH0 q11EdgeS004G019082P08AtanP6 q11EdgeS004G019082P08AtanSeries
    q11EdgeS004G019082P08AtanDown_exact q11EdgeS004G019082P08AtanUp_exact q11EdgeS004G019082P08AtanH0_exact q11EdgeS004G019082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P08AtanDown = N3.frac (110346864965) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G019082P08AtanUp = N3.frac (55173432483) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G019082P08AtanH0 = N3.frac (1783527205099164691564391960166568485279294260650121120076026883652891688720059420757158166972448980601990756462596089377593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6b7cb23ecc3f265
  have hBridge7 : q11EdgeS004G019082P08AtanP6 = N3.frac (3259267368904357404054818459240255979756037274397453334931150787329470756909541396412495328624084155759301812506820342192187744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8815feedd69c082b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (110346864965 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110346864965 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G019082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (110346864965 : Int) * (1783527205099164691564391960166568485279294260650121120076026883652891688720059420757158166972448980601990756462596089377593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (196806635662481385654351834230831991552538874090458428347923889064155405106963210589066250308055750537839778413556291747886325667729245 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanH0) = N3.frac (196806635662481385654351834230831991552538874090458428347923889064155405106963210589066250308055750537839778413556291747886325667729245) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (110346864965 : Int) * (3259267368904357404054818459240255979756037274397453334931150787329470756909541396412495328624084155759301812506820342192187744140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (359649936241319966465334995979373883090173218761442434889536613501498542577613505190007157466375113582367704147369852441396433080613516845703125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanP6) = N3.frac (359649936241319966465334995979373883090173218761442434889536613501498542577613505190007157466375113582367704147369852441396433080613516845703125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (359649936241319966465334995979373883090173218761442434889536613501498542577613505190007157466375113582367704147369852441396433080613516845703125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (359649936241319966465334995979373883090173218761442434889536613501498542577613505190007157466375113582367704147369852441396433080613516845703125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanP6) / (13 : Rat)) = N3.frac (359649936241319966465334995979373883090173218761442434889536613501498542577613505190007157466375113582367704147369852441396433080613516845703125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((196806635662481385654351834230831991552538874090458428347923889064155405106963210589066250308055750537839778413556291747886325667729245 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (359649936241319966465334995979373883090173218761442434889536613501498542577613505190007157466375113582367704147369852441396433080613516845703125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3093020103209969980713022607523906169424363903934459329719249520972602171151711736165190204811221267523711180363652462084136109476354918377560026754289892856935 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanH0) - ((q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanP6) / (13 : Rat))) = N3.frac (3093020103209969980713022607523906169424363903934459329719249520972602171151711736165190204811221267523711180363652462084136109476354918377560026754289892856935) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((196806635662481385654351834230831991552538874090458428347923889064155405106963210589066250308055750537839778413556291747886325667729245 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (359649936241319966465334995979373883090173218761442434889536613501498542577613505190007157466375113582367704147369852441396433080613516845703125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3093020103210468455524653076997427123728791316136422309800452880187359068898024813145202777129414617443959576271077623722084364091838693833809757088638037388185 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanH0) + ((q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanP6) / (13 : Rat))) = N3.frac (3093020103210468455524653076997427123728791316136422309800452880187359068898024813145202777129414617443959576271077623722084364091838693833809757088638037388185) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((55173432483 : Int) * 1099511627776 - (110346864965 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G019082P08AtanUp - q11EdgeS004G019082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3093020103210468455524653076997427123728791316136422309800452880187359068898024813145202777129414617443959576271077623722084364091838693833809757088638037388185 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3093020103238592288214449851009943933171997951384911430467721605285449213947289787140230045601078455126458575439256504544557116357503784646704465250962405583769 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanH0) + ((q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G019082P08AtanUp - q11EdgeS004G019082P08AtanDown)) = N3.frac (3093020103238592288214449851009943933171997951384911430467721605285449213947289787140230045601078455126458575439256504544557116357503784646704465250962405583769) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G019082P08AtanSeries.lo = N3.frac (3093020103209969980713022607523906169424363903934459329719249520972602171151711736165190204811221267523711180363652462084136109476354918377560026754289892856935) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fd73a3540c0dcd1
  have hBridge52 : q11EdgeS004G019082P08AtanSeries.hi = N3.frac (3093020103238592288214449851009943933171997951384911430467721605285449213947289787140230045601078455126458575439256504544557116357503784646704465250962405583769) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a10ba13c5304cf6
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3093020103209969980713022607523906169424363903934459329719249520972602171151711736165190204811221267523711180363652462084136109476354918377560026754289892856935 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3093020103209969980713022607523906169424363903934459329719249520972602171151711736165190204811221267523711180363652462084136109476354918377560026754289892856935 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanH0) - ((q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanP6) / (13 : Rat))) = q11EdgeS004G019082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3093020103238592288214449851009943933171997951384911430467721605285449213947289787140230045601078455126458575439256504544557116357503784646704465250962405583769 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3093020103238592288214449851009943933171997951384911430467721605285449213947289787140230045601078455126458575439256504544557116357503784646704465250962405583769 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanH0) + ((q11EdgeS004G019082P08AtanDown * q11EdgeS004G019082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G019082P08AtanUp - q11EdgeS004G019082P08AtanDown)) = q11EdgeS004G019082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0d583325d82eb89f : q11EdgeS004G019082P08AtanShifted.lo = N3.frac (10963283039091511844019943252495978587969716681781614307585859028924745579327305815497159926931018360296589411605548331585336244474415396318744743523871798837639876378809075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c60844d283222d5 : q11EdgeS004G019082P08AtanShifted.hi = N3.frac (10963283039105160023804884794428130427802389763942523119391423077511754323572928169826717879840236161051867743827992658226092965072546476848040023261161817085667553776745576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P08AtanShifted_exact : atanS q11EdgeS004G019082P08AtanReduced = q11EdgeS004G019082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G019082P08AtanReduced q11EdgeS004G019082P08AtanRatio q11EdgeS004G019082P08AtanIndex q11EdgeS004G019082P08AtanSeries q11EdgeS004G019082P08AtanShifted
    q11EdgeS004G019082P08AtanIndex_exact q11EdgeS004G019082P08AtanRatio_exact q11EdgeS004G019082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G019082P08AtanSeries.lo = N3.frac (3093020103209969980713022607523906169424363903934459329719249520972602171151711736165190204811221267523711180363652462084136109476354918377560026754289892856935) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fd73a3540c0dcd1
  have hBridge9 : q11EdgeS004G019082P08AtanSeries.hi = N3.frac (3093020103238592288214449851009943933171997951384911430467721605285449213947289787140230045601078455126458575439256504544557116357503784646704465250962405583769) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a10ba13c5304cf6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3093020103209969980713022607523906169424363903934459329719249520972602171151711736165190204811221267523711180363652462084136109476354918377560026754289892856935 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10963283039091511844019943252495978587969716681781614307585859028924745579327305815497159926931018360296589411605548331585336244474415396318744743523871798837639876378809075859 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G019082P08AtanSeries.lo) = N3.frac (10963283039091511844019943252495978587969716681781614307585859028924745579327305815497159926931018360296589411605548331585336244474415396318744743523871798837639876378809075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3093020103238592288214449851009943933171997951384911430467721605285449213947289787140230045601078455126458575439256504544557116357503784646704465250962405583769 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10963283039105160023804884794428130427802389763942523119391423077511754323572928169826717879840236161051867743827992658226092965072546476848040023261161817085667553776745576301 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G019082P08AtanSeries.hi) = N3.frac (10963283039105160023804884794428130427802389763942523119391423077511754323572928169826717879840236161051867743827992658226092965072546476848040023261161817085667553776745576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G019082P08AtanShifted.lo = N3.frac (10963283039091511844019943252495978587969716681781614307585859028924745579327305815497159926931018360296589411605548331585336244474415396318744743523871798837639876378809075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d583325d82eb89f
  have hBridge21 : q11EdgeS004G019082P08AtanShifted.hi = N3.frac (10963283039105160023804884794428130427802389763942523119391423077511754323572928169826717879840236161051867743827992658226092965072546476848040023261161817085667553776745576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c60844d283222d5
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10963283039091511844019943252495978587969716681781614307585859028924745579327305815497159926931018360296589411605548331585336244474415396318744743523871798837639876378809075859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10963283039091511844019943252495978587969716681781614307585859028924745579327305815497159926931018360296589411605548331585336244474415396318744743523871798837639876378809075859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G019082P08AtanSeries.lo) = q11EdgeS004G019082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10963283039105160023804884794428130427802389763942523119391423077511754323572928169826717879840236161051867743827992658226092965072546476848040023261161817085667553776745576301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10963283039105160023804884794428130427802389763942523119391423077511754323572928169826717879840236161051867743827992658226092965072546476848040023261161817085667553776745576301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G019082P08AtanSeries.hi) = q11EdgeS004G019082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G019082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_12c38623c6cc4f44 : q11EdgeS004G019082P08AtanPositive.lo = N3.frac (12198089939355336906168083833437268029127043049989403438496359249160862830611773482781888067859651190434809082169860436184136250387185618559063748717453127057817365955400435859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7b2710bb7690703 : q11EdgeS004G019082P08AtanPositive.hi = N3.frac (12198089939368985086026750315335760724227088197097111852207722618229876501578533266949391194198393273852445865046714939204323816328579670787664124115297849070888635115968657261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P08AtanPositive_exact : atanP q11EdgeS004G019082P08AtanMagnitude = q11EdgeS004G019082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G019082P08AtanMagnitude q11EdgeS004G019082P08AtanReduced q11EdgeS004G019082P08AtanShifted q11EdgeS004G019082P08AtanPositive
    q11EdgeS004G019082P08AtanReduced_exact q11EdgeS004G019082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P08AtanMagnitude = N3.frac (190367877625071501599) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (1 : Int) * 175057792790000000000 < (190367877625071501599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15310084835071501598 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G019082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G019082P08AtanShifted.lo = N3.frac (10963283039091511844019943252495978587969716681781614307585859028924745579327305815497159926931018360296589411605548331585336244474415396318744743523871798837639876378809075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d583325d82eb89f
  have hBridge24 : q11EdgeS004G019082P08AtanShifted.hi = N3.frac (10963283039105160023804884794428130427802389763942523119391423077511754323572928169826717879840236161051867743827992658226092965072546476848040023261161817085667553776745576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c60844d283222d5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10963283039105160023804884794428130427802389763942523119391423077511754323572928169826717879840236161051867743827992658226092965072546476848040023261161817085667553776745576301 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12198089939355336906168083833437268029127043049989403438496359249160862830611773482781888067859651190434809082169860436184136250387185618559063748717453127057817365955400435859 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082P08AtanShifted.hi) = N3.frac (12198089939355336906168083833437268029127043049989403438496359249160862830611773482781888067859651190434809082169860436184136250387185618559063748717453127057817365955400435859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10963283039091511844019943252495978587969716681781614307585859028924745579327305815497159926931018360296589411605548331585336244474415396318744743523871798837639876378809075859 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12198089939368985086026750315335760724227088197097111852207722618229876501578533266949391194198393273852445865046714939204323816328579670787664124115297849070888635115968657261 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082P08AtanShifted.lo) = N3.frac (12198089939368985086026750315335760724227088197097111852207722618229876501578533266949391194198393273852445865046714939204323816328579670787664124115297849070888635115968657261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G019082P08AtanPositive.lo = N3.frac (12198089939355336906168083833437268029127043049989403438496359249160862830611773482781888067859651190434809082169860436184136250387185618559063748717453127057817365955400435859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12c38623c6cc4f44
  have hBridge46 : q11EdgeS004G019082P08AtanPositive.hi = N3.frac (12198089939368985086026750315335760724227088197097111852207722618229876501578533266949391194198393273852445865046714939204323816328579670787664124115297849070888635115968657261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7b2710bb7690703
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (12198089939355336906168083833437268029127043049989403438496359249160862830611773482781888067859651190434809082169860436184136250387185618559063748717453127057817365955400435859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12198089939355336906168083833437268029127043049989403438496359249160862830611773482781888067859651190434809082169860436184136250387185618559063748717453127057817365955400435859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082P08AtanShifted.hi) = q11EdgeS004G019082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (12198089939368985086026750315335760724227088197097111852207722618229876501578533266949391194198393273852445865046714939204323816328579670787664124115297849070888635115968657261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12198089939368985086026750315335760724227088197097111852207722618229876501578533266949391194198393273852445865046714939204323816328579670787664124115297849070888635115968657261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082P08AtanShifted.lo) = q11EdgeS004G019082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G019082P08AtanValue_exact : atanI q11EdgeS004G019082P08AtanArgument = q11EdgeS004G019082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G019082P08AtanArgument q11EdgeS004G019082P08AtanMagnitude q11EdgeS004G019082P08AtanPositive q11EdgeS004G019082P08AtanValue
    q11EdgeS004G019082P08AtanMagnitude_exact q11EdgeS004G019082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P08AtanArgument = N3.frac (190367877625071501599) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (0 : Int) * 175057792790000000000 ≤ (190367877625071501599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190367877625071501599 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G019082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082P08AtanPositive.lo = N3.frac (12198089939355336906168083833437268029127043049989403438496359249160862830611773482781888067859651190434809082169860436184136250387185618559063748717453127057817365955400435859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12c38623c6cc4f44
  have hBridge10 : q11EdgeS004G019082P08AtanPositive.hi = N3.frac (12198089939368985086026750315335760724227088197097111852207722618229876501578533266949391194198393273852445865046714939204323816328579670787664124115297849070888635115968657261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7b2710bb7690703
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (909593261866 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (12198089939355336906168083833437268029127043049989403438496359249160862830611773482781888067859651190434809082169860436184136250387185618559063748717453127057817365955400435859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6834247567924806999950696902623688348843783859963664702480237232192796862023684812005702452375358277903211158087641251960587998263238140344424734817939435343018649228970819584 rfl
  have hInt13 : (12198089939355336906168083833437268029127043049989403438496359249160862830611773482781888067859651190434809082169860436184136250387185618559063748717453127057817365955400435859 : Int) * 1099511627776 < ((909593261866 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7910740425343364053523716086736232032316080236437320641747248735396237823881171720465987678506676997982957910564953087900431133847702612664293617708404756656981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G019082P08AtanPositive.lo) = N3.frac (909593261866) 1099511627776 := root129_rdn_cert (909593261866 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((909593261868 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (12198089939368985086026750315335760724227088197097111852207722618229876501578533266949391194198393273852445865046714939204323816328579670787664124115297849070888635115968657261 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7095592027238637079379225903559666835169776120514654711543422312063084054504623761813299632252719370079220859876985729157081050665456603224620284973805947177612876039151681535 rfl
  have hInt17 : (12198089939368985086026750315335760724227088197097111852207722618229876501578533266949391194198393273852445865046714939204323816328579670787664124115297849070888635115968657261 : Int) * 1099511627776 ≤ (909593261868 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7649395966029533974095187085800253545990087975886330632684063655525950631400232770658390498629315905806948208775608610703938081445484149784098067552538244822387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G019082P08AtanPositive.hi) = N3.frac (909593261868) 1099511627776 := root129_rup_cert (909593261868 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G019082P08AtanValue.lo = N3.frac (454796630933) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G019082P08AtanValue.hi = N3.frac (227398315467) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (909593261866 : Int) * 549755813888 = (454796630933 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G019082P08AtanPositive.lo) = q11EdgeS004G019082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (909593261868 : Int) * 274877906944 = (227398315467 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G019082P08AtanPositive.hi) = q11EdgeS004G019082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G019082P08 : EV := ⟨⟨((-54137408109 : Rat) / 549755813888), ((-27068704053 : Rat) / 274877906944)⟩, ⟨((265398619943 : Rat) / 2199023255552), ((132699309975 : Rat) / 1099511627776)⟩, ⟨((454796630933 : Rat) / 549755813888), ((227398315467 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G019082P08AtU_exact : edge q11EdgeS004G019082P08U q11EdgeS004G019082Y = q11EdgeS004G019082P08 := by
  refine q11Edge082_exact q11EdgeS004G019082P08U q11EdgeS004G019082Y q11EdgeS004G019082P08LogArgument q11EdgeS004G019082P08AtanArgument q11EdgeS004G019082P08LogValue q11EdgeS004G019082P08AtanValue q11EdgeS004G019082P08
    q11EdgeS004G019082P08LogArgument_exact q11EdgeS004G019082P08AtanArgument_exact q11EdgeS004G019082P08LogValue_exact q11EdgeS004G019082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P08U = N3.frac (190367877625071501599) (229218770443457005000) := rfl
  have hBridge5 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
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
  have hInt17 : 0 < (229218770443457005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229218770443457004999 rfl
  have hInt18 : (0 : Int) * 229218770443457005000 ≤ (190367877625071501599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190367877625071501599 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G019082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (45843754088691401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45843754088691400 rfl
  have hInt22 : (0 : Int) * 45843754088691401 ≤ (35011558558000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35011558558000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G019082P08LogValue.lo = N3.frac (265398619943) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G019082P08LogValue.hi = N3.frac (132699309975) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (265398619943 : Int) * (2199023255552 : Int) = (265398619943 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P08LogValue.lo) = N3.frac (265398619943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (132699309975 : Int) * (1099511627776 : Int) = (132699309975 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P08LogValue.hi) = N3.frac (132699309975) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G019082P08AtanValue.lo = N3.frac (454796630933) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G019082P08AtanValue.hi = N3.frac (227398315467) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((265398619943 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1933624635609 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1933624635609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (190367877625071501599 : Int) * (-1933624635609 : Int) * (504057406814197377872439541760000 : Int) = (-368100018004437586601936835838791 : Int) * 229218770443457005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P08LogValue.lo) - (1 : Rat))) = N3.frac (-368100018004437586601936835838791) (504057406814197377872439541760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (196897424536795850731421696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35011558558000000 : Int) * (454796630933 : Int) * (196897424536795850731421696 : Int) = (124399522467905028707921875 : Int) * 45843754088691401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G019082Y * q11EdgeS004G019082P08AtanValue.lo) = N3.frac (124399522467905028707921875) (196897424536795850731421696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (196897424536795850731421696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-368100018004437586601936835838791 : Int) * 196897424536795850731421696 + (124399522467905028707921875 : Int) * 504057406814197377872439541760000) * (504057406814197377872439541760000 : Int) = (-49637240486600713109656835838791 : Int) * 504057406814197377872439541760000 * 196897424536795850731421696 := rfl
  have hBridge57 : ((q11EdgeS004G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P08AtanValue.lo)) = N3.frac (-49637240486600713109656835838791) (504057406814197377872439541760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((132699309975 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-966812317801 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P08LogValue.hi) - (1 : Rat)) = N3.frac (-966812317801) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (252028703407098688936219770880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (190367877625071501599 : Int) * (-966812317801 : Int) * (252028703407098688936219770880000 : Int) = (-184050009001552505729280667663799 : Int) * 229218770443457005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P08LogValue.hi) - (1 : Rat))) = N3.frac (-184050009001552505729280667663799) (252028703407098688936219770880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (98448712268397925365710848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35011558558000000 : Int) * (227398315467 : Int) * (98448712268397925365710848 : Int) = (62199761234089278254578125 : Int) * 45843754088691401 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G019082Y * q11EdgeS004G019082P08AtanValue.hi) = N3.frac (62199761234089278254578125) (98448712268397925365710848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (252028703407098688936219770880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (98448712268397925365710848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (252028703407098688936219770880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-184050009001552505729280667663799 : Int) * 98448712268397925365710848 + (62199761234089278254578125 : Int) * 252028703407098688936219770880000) * (252028703407098688936219770880000 : Int) = (-24818620242283953397560667663799 : Int) * 252028703407098688936219770880000 * 98448712268397925365710848 := rfl
  have hBridge77 : ((q11EdgeS004G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P08AtanValue.hi)) = N3.frac (-24818620242283953397560667663799) (252028703407098688936219770880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (504057406814197377872439541760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-108274816218 : Int) * 504057406814197377872439541760000 ≤ (-49637240486600713109656835838791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 397761574154720873505429529821184 rfl
  have hInt80 : (-49637240486600713109656835838791 : Int) * 1099511627776 < ((-108274816218 : Int)+1) * 504057406814197377872439541760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106295832659476504367010011938815 rfl
  have hBridge81 : (rdn ((q11EdgeS004G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P08AtanValue.lo))) = N3.frac (-108274816218) 1099511627776 := root129_rdn_cert (-108274816218 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (252028703407098688936219770880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-108274816212 : Int)-1) * 252028703407098688936219770880000 < (-24818620242283953397560667663799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56284359965996800271963679358975 rfl
  have hInt84 : (-24818620242283953397560667663799 : Int) * 1099511627776 ≤ (-108274816212 : Int) * 252028703407098688936219770880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195744343441101888664256091521024 rfl
  have hBridge85 : (rup ((q11EdgeS004G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P08AtanValue.hi))) = N3.frac (-108274816212) 1099511627776 := root129_rup_cert (-108274816212 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G019082P08.g.lo = N3.frac (-54137408109) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-108274816218 : Int) * 549755813888 = (-54137408109 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P08AtanValue.lo))) = q11EdgeS004G019082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G019082P08.g.hi = N3.frac (-27068704053) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-108274816212 : Int) * 274877906944 = (-27068704053 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G019082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P08AtanValue.hi))) = q11EdgeS004G019082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G019082P08.l.lo = N3.frac (265398619943) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (265398619943 : Int) * 2199023255552 = (265398619943 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P08LogValue.lo) = q11EdgeS004G019082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G019082P08.l.hi = N3.frac (132699309975) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (132699309975 : Int) * 1099511627776 = (132699309975 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P08LogValue.hi) = q11EdgeS004G019082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G019082P08.a.lo = N3.frac (454796630933) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (454796630933 : Int) * 549755813888 = (454796630933 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G019082P08AtanValue.lo = q11EdgeS004G019082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G019082P08.a.hi = N3.frac (227398315467) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (227398315467 : Int) * 274877906944 = (227398315467 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G019082P08AtanValue.hi = q11EdgeS004G019082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G019082P08_exact : edge (q11EdgeS004G019082X - pinnedEdge 8) q11EdgeS004G019082Y = q11EdgeS004G019082P08 := by
  rw [q11EdgeS004G019082P08U_exact]
  exact q11EdgeS004G019082P08AtU_exact

end Li2Lean.P0.Q11Data
end
