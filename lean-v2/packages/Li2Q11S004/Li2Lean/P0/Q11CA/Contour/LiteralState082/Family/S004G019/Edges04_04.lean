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
def q11EdgeS004G019082P04U : Rat := ((304977262846800004099 : Rat) / 229218770443457005000)
def q11EdgeS004G019082P04LogArgument : Rat := ((123656361670032714124573840818066416801801 : Rat) / 52541244723610238664621815283570025000000)
def q11EdgeS004G019082P04AtanArgument : Rat := ((304977262846800004099 : Rat) / 175057792790000000000)
theorem q11EdgeS004G019082P04U_exact : q11EdgeS004G019082X - pinnedEdge 4 = q11EdgeS004G019082P04U := by
  have hBridge1 : q11EdgeS004G019082X = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((476891340679392757849 : Int) * 32 - (24 : Int) * 229218770443457005000) * (229218770443457005000 : Int) = (304977262846800004099 : Int) * 229218770443457005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G019082X - pinnedEdge 4) = N3.frac (304977262846800004099) (229218770443457005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G019082P04U = N3.frac (304977262846800004099) (229218770443457005000) := rfl
  have hInt9 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (304977262846800004099 : Int) * 229218770443457005000 = (304977262846800004099 : Int) * 229218770443457005000 := rfl
  have hBridge12 : (q11EdgeS004G019082X - pinnedEdge 4) = q11EdgeS004G019082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G019082P04LogArgument_exact : q11EdgeS004G019082P04U ^ 2 + q11EdgeS004G019082Y ^ 2 = q11EdgeS004G019082P04LogArgument := by
  have hBridge1 : q11EdgeS004G019082P04U = N3.frac (304977262846800004099) (229218770443457005000) := rfl
  have hInt2 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (304977262846800004099 : Int) * (304977262846800004099 : Int) * (52541244723610238664621815283570025000000 : Int) = (93011130853526138140473840818066416801801 : Int) * 229218770443457005000 * 229218770443457005000 := rfl
  have hBridge6 : (q11EdgeS004G019082P04U * q11EdgeS004G019082P04U) = N3.frac (93011130853526138140473840818066416801801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P04U ^ 2) = (q11EdgeS004G019082P04U * q11EdgeS004G019082P04U) := pow_two q11EdgeS004G019082P04U
  have hBridge8 : (q11EdgeS004G019082P04U ^ 2) = N3.frac (93011130853526138140473840818066416801801) (52541244723610238664621815283570025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((93011130853526138140473840818066416801801 : Int) * 2101649788944409546584872611342801 + (1225809232660263039364000000000000 : Int) * 52541244723610238664621815283570025000000) * (52541244723610238664621815283570025000000 : Int) = (123656361670032714124573840818066416801801 : Int) * 52541244723610238664621815283570025000000 * 2101649788944409546584872611342801 := rfl
  have hBridge21 : ((q11EdgeS004G019082P04U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = N3.frac (123656361670032714124573840818066416801801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G019082P04LogArgument = N3.frac (123656361670032714124573840818066416801801) (52541244723610238664621815283570025000000) := rfl
  have hInt23 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123656361670032714124573840818066416801801 : Int) * 52541244723610238664621815283570025000000 = (123656361670032714124573840818066416801801 : Int) * 52541244723610238664621815283570025000000 := rfl
  have hBridge26 : ((q11EdgeS004G019082P04U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = q11EdgeS004G019082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G019082P04AtanArgument_exact : q11EdgeS004G019082P04U / q11EdgeS004G019082Y = q11EdgeS004G019082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G019082P04U = N3.frac (304977262846800004099) (229218770443457005000) := rfl
  have hBridge2 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35011558558000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (304977262846800004099 : Int) * 45843754088691401 * (175057792790000000000 : Int) = (304977262846800004099 : Int) * 229218770443457005000 * (35011558558000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G019082P04U / q11EdgeS004G019082Y) = N3.frac (304977262846800004099) (175057792790000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G019082P04AtanArgument = N3.frac (304977262846800004099) (175057792790000000000) := rfl
  have hInt10 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (304977262846800004099 : Int) * 175057792790000000000 = (304977262846800004099 : Int) * 175057792790000000000 := rfl
  have hBridge13 : (q11EdgeS004G019082P04U / q11EdgeS004G019082Y) = q11EdgeS004G019082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G019082P04LogK : Int := 1
def q11EdgeS004G019082P04LogDown : Rat := ((1293855981333 : Rat) / 1099511627776)
def q11EdgeS004G019082P04LogUp : Rat := ((646927990667 : Rat) / 549755813888)
def q11EdgeS004G019082P04LogY : Rat := ((194344353557 : Rat) / 2393367609109)
theorem q11EdgeS004G019082P04LogK_exact : logRed q11EdgeS004G019082P04LogArgument = q11EdgeS004G019082P04LogK := by
  have hBridge1 : q11EdgeS004G019082P04LogArgument = N3.frac (123656361670032714124573840818066416801801) (52541244723610238664621815283570025000000) := rfl
  have hInt2 : (52541244723610238664621815283570025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-16070686044959237649752557280117465561799 : Int) * 123656361670032714124573840818066416801801 + (37822525452428580490404196734936327840292 : Int) * 52541244723610238664621815283570025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G019082P04LogArgument.num = (123656361670032714124573840818066416801801 : Int) ∧ q11EdgeS004G019082P04LogArgument.den = (52541244723610238664621815283570025000000 : Nat) := N3.canonical hInt2 (-16070686044959237649752557280117465561799) (37822525452428580490404196734936327840292) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 123656361670032714124573840818066416801801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (123656361670032714124573840818066416801801 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 123656361670032714124573840818066416801801 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 52541244723610238664621815283570025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (52541244723610238664621815283570025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 52541244723610238664621815283570025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (105082489447220477329243630567140050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (123656361670032714124573840818066416801801 : Int) * 1 * (105082489447220477329243630567140050000000 : Int) = (123656361670032714124573840818066416801801 : Int) * 52541244723610238664621815283570025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G019082P04LogArgument / pow2z (1 : Int)) = N3.frac (123656361670032714124573840818066416801801) (105082489447220477329243630567140050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (105082489447220477329243630567140050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105082489447220477329243630567140049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (123656361670032714124573840818066416801801 : Int) * 3 ≤ (4 : Int) * 105082489447220477329243630567140050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49360872778783766943252999814360949594597 rfl
  have hBridge42 : (q11EdgeS004G019082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (105082489447220477329243630567140050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105082489447220477329243630567140049999999 rfl
  have hInt45 : (2 : Int) * 105082489447220477329243630567140050000000 ≤ (123656361670032714124573840818066416801801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160804106115657187715234261319919150405403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G019082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G019082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G019082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 123656361670032714124573840818066416801801 : Int) - (Nat.log2 52541244723610238664621815283570025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G019082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G019082P04LogDown_exact : rdn (q11EdgeS004G019082P04LogArgument / pow2z q11EdgeS004G019082P04LogK) = q11EdgeS004G019082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G019082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G019082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P04LogArgument = N3.frac (123656361670032714124573840818066416801801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (105082489447220477329243630567140050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123656361670032714124573840818066416801801 : Int) * 1 * (105082489447220477329243630567140050000000 : Int) = (123656361670032714124573840818066416801801 : Int) * 52541244723610238664621815283570025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P04LogArgument / pow2z q11EdgeS004G019082P04LogK) = N3.frac (123656361670032714124573840818066416801801) (105082489447220477329243630567140050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (105082489447220477329243630567140050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1293855981333 : Int) * 105082489447220477329243630567140050000000 ≤ (123656361670032714124573840818066416801801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27375902240253994093812670631206828424576 rfl
  have hInt18 : (123656361670032714124573840818066416801801 : Int) * 1099511627776 < ((1293855981333 : Int)+1) * 105082489447220477329243630567140050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77706587206966483235430959935933221575423 rfl
  have hBridge19 : (rdn (q11EdgeS004G019082P04LogArgument / pow2z q11EdgeS004G019082P04LogK)) = N3.frac (1293855981333) 1099511627776 := root129_rdn_cert (1293855981333 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082P04LogDown = N3.frac (1293855981333) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1293855981333 : Int) * 1099511627776 = (1293855981333 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G019082P04LogArgument / pow2z q11EdgeS004G019082P04LogK)) = q11EdgeS004G019082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082P04LogUp_exact : rup (q11EdgeS004G019082P04LogArgument / pow2z q11EdgeS004G019082P04LogK) = q11EdgeS004G019082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G019082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G019082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P04LogArgument = N3.frac (123656361670032714124573840818066416801801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (105082489447220477329243630567140050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123656361670032714124573840818066416801801 : Int) * 1 * (105082489447220477329243630567140050000000 : Int) = (123656361670032714124573840818066416801801 : Int) * 52541244723610238664621815283570025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P04LogArgument / pow2z q11EdgeS004G019082P04LogK) = N3.frac (123656361670032714124573840818066416801801) (105082489447220477329243630567140050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (105082489447220477329243630567140050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1293855981334 : Int)-1) * 105082489447220477329243630567140050000000 < (123656361670032714124573840818066416801801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27375902240253994093812670631206828424575 rfl
  have hInt18 : (123656361670032714124573840818066416801801 : Int) * 1099511627776 ≤ (1293855981334 : Int) * 105082489447220477329243630567140050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77706587206966483235430959935933221575424 rfl
  have hBridge19 : (rup (q11EdgeS004G019082P04LogArgument / pow2z q11EdgeS004G019082P04LogK)) = N3.frac (1293855981334) 1099511627776 := root129_rup_cert (1293855981334 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082P04LogUp = N3.frac (646927990667) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1293855981334 : Int) * 549755813888 = (646927990667 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G019082P04LogArgument / pow2z q11EdgeS004G019082P04LogK)) = q11EdgeS004G019082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082P04LogY_exact : logCoordinate q11EdgeS004G019082P04LogDown = q11EdgeS004G019082P04LogY := by
  have hBridge1 : q11EdgeS004G019082P04LogDown = N3.frac (1293855981333) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1293855981333 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (194344353557 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G019082P04LogDown - (1 : Rat)) = N3.frac (194344353557) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1293855981333 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2393367609109 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G019082P04LogDown + (1 : Rat)) = N3.frac (2393367609109) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (194344353557 : Int) * 1099511627776 * (2393367609109 : Int) = (194344353557 : Int) * 1099511627776 * (2393367609109 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G019082P04LogDown - (1 : Rat)) / (q11EdgeS004G019082P04LogDown + (1 : Rat))) = N3.frac (194344353557) (2393367609109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G019082P04LogDown = ((q11EdgeS004G019082P04LogDown - (1 : Rat)) / (q11EdgeS004G019082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G019082P04LogDown = N3.frac (194344353557) (2393367609109) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G019082P04LogY = N3.frac (194344353557) (2393367609109) := rfl
  have hInt23 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (194344353557 : Int) * 2393367609109 = (194344353557 : Int) * 2393367609109 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G019082P04LogDown = q11EdgeS004G019082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G019082P04LogH0 : Rat := ((21416800722086029189006107493909115926738417601750691996616378240917549495035913635426411357323780613369140676134448614693975948 : Rat) / 21369646132201081564505032493391246610949785586014874760351229341640895153606111789891892039776579077628756707616501012766234465)
def q11EdgeS004G019082P04LogH1 : Rat := ((1248475768351330346927655124544821771390263228015112638768128951031402201283913981215202896010908459267 : Rat) / 3730598508450740222901712822205353110586271097245270107730201219466879066232772421632123891081135276265)
def q11EdgeS004G019082P04LogH2 : Rat := ((130870209935306743283915206387114192299803068446636016261214977213727287547488 : Rat) / 651267931399357890675195119714672054462042495583313415646778820820835668454065)
def q11EdgeS004G019082P04LogH3 : Rat := ((3265173947568429209808048330584334648176243445412415 : Rat) / 22738974323202719929979673379739604217357060272897573)
def q11EdgeS004G019082P04LogH4 : Rat := ((63350221185488835184482932 : Rat) / 567092642720880970957614219)
def q11EdgeS004G019082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082P04LogP1 : Rat := ((37769727759488218552249 : Rat) / 5728208512332131019773881)
def q11EdgeS004G019082P04LogP2 : Rat := ((1426552335025854925691914051714742109542958001 : Rat) / 32812372760754285613246281933246182131828369802161)
def q11EdgeS004G019082P04LogP3 : Rat := ((53880493328588770085326521746697268357264790721992308881321231094249 : Rat) / 187956112957967645216506528056182411100156564381908633664294031982925156841)
def q11EdgeS004G019082P04LogP4 : Rat := ((2035051564567719034234771439368486617888471650500425415167173791143461876761131608849916001 : Rat) / 1076651806190689819019253339741804649519847358512343465434401506339647638162416283299314254280269921)
def q11EdgeS004G019082P04LogP5 : Rat := ((76863343570243308371255032288950615021186130083410104139103300777480002752684187194765246579055629904933479636249 : Rat) / 6167286041039273178789331166923880695800803920927813783651148439146001487332211194773994816674337396141055326873449065733401)
def q11EdgeS004G019082P04LogP6 : Rat := ((2903107561332098960892669941562113547217083368422261240575852203399444078050090839896941281876380806101842616423514450866650409920874001 : Rat) / 35327500398268292951081939753776449771432201660022647597085407084229478660820587706683996697779452309320768829312321557045407890572096092904449099281)
theorem q11EdgeS004G019082P04LogH6_exact : hsum (q11EdgeS004G019082P04LogY ^ 2) 6 0 = q11EdgeS004G019082P04LogH6 := by
  have hBridge1 : q11EdgeS004G019082P04LogY = N3.frac (194344353557) (2393367609109) := rfl
  have hInt2 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (194344353557 : Int) * (194344353557 : Int) * (5728208512332131019773881 : Int) = (37769727759488218552249 : Int) * 2393367609109 * 2393367609109 := rfl
  have hBridge6 : (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) = N3.frac (37769727759488218552249) (5728208512332131019773881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P04LogY ^ 2) = (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) := pow_two q11EdgeS004G019082P04LogY
  have hBridge8 : (q11EdgeS004G019082P04LogY ^ 2) = N3.frac (37769727759488218552249) (5728208512332131019773881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G019082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G019082P04LogH5_exact : hsum (q11EdgeS004G019082P04LogY ^ 2) 5 1 = q11EdgeS004G019082P04LogH5 := by
  have hBridge1 : q11EdgeS004G019082P04LogY = N3.frac (194344353557) (2393367609109) := rfl
  have hInt2 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (194344353557 : Int) * (194344353557 : Int) * (5728208512332131019773881 : Int) = (37769727759488218552249 : Int) * 2393367609109 * 2393367609109 := rfl
  have hBridge6 : (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) = N3.frac (37769727759488218552249) (5728208512332131019773881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P04LogY ^ 2) = (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) := pow_two q11EdgeS004G019082P04LogY
  have hBridge8 : (q11EdgeS004G019082P04LogY ^ 2) = N3.frac (37769727759488218552249) (5728208512332131019773881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37769727759488218552249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5728208512332131019773881 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G019082P04LogY ^ 2) * q11EdgeS004G019082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082P04LogY ^ 2) * q11EdgeS004G019082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082P04LogY ^ 2) * q11EdgeS004G019082P04LogH6)) = q11EdgeS004G019082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P04LogY ^ 2) 5 0 q11EdgeS004G019082P04LogH6 q11EdgeS004G019082P04LogH5 q11EdgeS004G019082P04LogH6_exact hBridge32
theorem q11EdgeS004G019082P04LogH4_exact : hsum (q11EdgeS004G019082P04LogY ^ 2) 4 2 = q11EdgeS004G019082P04LogH4 := by
  have hBridge1 : q11EdgeS004G019082P04LogY = N3.frac (194344353557) (2393367609109) := rfl
  have hInt2 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (194344353557 : Int) * (194344353557 : Int) * (5728208512332131019773881 : Int) = (37769727759488218552249 : Int) * 2393367609109 * 2393367609109 := rfl
  have hBridge6 : (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) = N3.frac (37769727759488218552249) (5728208512332131019773881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P04LogY ^ 2) = (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) := pow_two q11EdgeS004G019082P04LogY
  have hBridge8 : (q11EdgeS004G019082P04LogY ^ 2) = N3.frac (37769727759488218552249) (5728208512332131019773881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P04LogH4 = N3.frac (63350221185488835184482932) (567092642720880970957614219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63010293635653441217512691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37769727759488218552249 : Int) * (1 : Int) * (63010293635653441217512691 : Int) = (37769727759488218552249 : Int) * 5728208512332131019773881 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G019082P04LogY ^ 2) * q11EdgeS004G019082P04LogH5) = N3.frac (37769727759488218552249) (63010293635653441217512691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63010293635653441217512691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (567092642720880970957614219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63010293635653441217512691 + (37769727759488218552249 : Int) * 9) * (567092642720880970957614219 : Int) = (63350221185488835184482932 : Int) * 9 * 63010293635653441217512691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082P04LogY ^ 2) * q11EdgeS004G019082P04LogH5)) = N3.frac (63350221185488835184482932) (567092642720880970957614219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (567092642720880970957614219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (567092642720880970957614219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63350221185488835184482932 : Int) * 567092642720880970957614219 = (63350221185488835184482932 : Int) * 567092642720880970957614219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082P04LogY ^ 2) * q11EdgeS004G019082P04LogH5)) = q11EdgeS004G019082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P04LogY ^ 2) 4 1 q11EdgeS004G019082P04LogH5 q11EdgeS004G019082P04LogH4 q11EdgeS004G019082P04LogH5_exact hBridge32
theorem q11EdgeS004G019082P04LogH3_exact : hsum (q11EdgeS004G019082P04LogY ^ 2) 3 3 = q11EdgeS004G019082P04LogH3 := by
  have hBridge1 : q11EdgeS004G019082P04LogY = N3.frac (194344353557) (2393367609109) := rfl
  have hInt2 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (194344353557 : Int) * (194344353557 : Int) * (5728208512332131019773881 : Int) = (37769727759488218552249 : Int) * 2393367609109 * 2393367609109 := rfl
  have hBridge6 : (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) = N3.frac (37769727759488218552249) (5728208512332131019773881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P04LogY ^ 2) = (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) := pow_two q11EdgeS004G019082P04LogY
  have hBridge8 : (q11EdgeS004G019082P04LogY ^ 2) = N3.frac (37769727759488218552249) (5728208512332131019773881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P04LogH3 = N3.frac (3265173947568429209808048330584334648176243445412415) (22738974323202719929979673379739604217357060272897573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P04LogH4 = N3.frac (63350221185488835184482932) (567092642720880970957614219) := rfl
  have hInt19 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (567092642720880970957614219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3248424903314674275711381911391372031051008610413939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37769727759488218552249 : Int) * (63350221185488835184482932 : Int) * (3248424903314674275711381911391372031051008610413939 : Int) = (2392720607679276299523774170423231017890690714068 : Int) * 5728208512332131019773881 * 567092642720880970957614219 := rfl
  have hBridge23 : ((q11EdgeS004G019082P04LogY ^ 2) * q11EdgeS004G019082P04LogH4) = N3.frac (2392720607679276299523774170423231017890690714068) (3248424903314674275711381911391372031051008610413939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3248424903314674275711381911391372031051008610413939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22738974323202719929979673379739604217357060272897573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3248424903314674275711381911391372031051008610413939 + (2392720607679276299523774170423231017890690714068 : Int) * 7) * (22738974323202719929979673379739604217357060272897573 : Int) = (3265173947568429209808048330584334648176243445412415 : Int) * 7 * 3248424903314674275711381911391372031051008610413939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082P04LogY ^ 2) * q11EdgeS004G019082P04LogH4)) = N3.frac (3265173947568429209808048330584334648176243445412415) (22738974323202719929979673379739604217357060272897573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22738974323202719929979673379739604217357060272897573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22738974323202719929979673379739604217357060272897573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3265173947568429209808048330584334648176243445412415 : Int) * 22738974323202719929979673379739604217357060272897573 = (3265173947568429209808048330584334648176243445412415 : Int) * 22738974323202719929979673379739604217357060272897573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082P04LogY ^ 2) * q11EdgeS004G019082P04LogH4)) = q11EdgeS004G019082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P04LogY ^ 2) 3 2 q11EdgeS004G019082P04LogH4 q11EdgeS004G019082P04LogH3 q11EdgeS004G019082P04LogH4_exact hBridge32
theorem q11EdgeS004G019082P04LogH2_exact : hsum (q11EdgeS004G019082P04LogY ^ 2) 2 4 = q11EdgeS004G019082P04LogH2 := by
  have hBridge1 : q11EdgeS004G019082P04LogY = N3.frac (194344353557) (2393367609109) := rfl
  have hInt2 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (194344353557 : Int) * (194344353557 : Int) * (5728208512332131019773881 : Int) = (37769727759488218552249 : Int) * 2393367609109 * 2393367609109 := rfl
  have hBridge6 : (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) = N3.frac (37769727759488218552249) (5728208512332131019773881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P04LogY ^ 2) = (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) := pow_two q11EdgeS004G019082P04LogY
  have hBridge8 : (q11EdgeS004G019082P04LogY ^ 2) = N3.frac (37769727759488218552249) (5728208512332131019773881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P04LogH2 = N3.frac (130870209935306743283915206387114192299803068446636016261214977213727287547488) (651267931399357890675195119714672054462042495583313415646778820820835668454065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P04LogH3 = N3.frac (3265173947568429209808048330584334648176243445412415) (22738974323202719929979673379739604217357060272897573) := rfl
  have hInt19 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22738974323202719929979673379739604217357060272897573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130253586279871578135039023942934410892408499116662683129355764164167133690813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37769727759488218552249 : Int) * (3265173947568429209808048330584334648176243445412415 : Int) * (130253586279871578135039023942934410892408499116662683129355764164167133690813 : Int) = (123324731087033029775236488835956281478913865994666626371842609912030771335 : Int) * 5728208512332131019773881 * 22738974323202719929979673379739604217357060272897573 := rfl
  have hBridge23 : ((q11EdgeS004G019082P04LogY ^ 2) * q11EdgeS004G019082P04LogH3) = N3.frac (123324731087033029775236488835956281478913865994666626371842609912030771335) (130253586279871578135039023942934410892408499116662683129355764164167133690813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130253586279871578135039023942934410892408499116662683129355764164167133690813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (651267931399357890675195119714672054462042495583313415646778820820835668454065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 130253586279871578135039023942934410892408499116662683129355764164167133690813 + (123324731087033029775236488835956281478913865994666626371842609912030771335 : Int) * 5) * (651267931399357890675195119714672054462042495583313415646778820820835668454065 : Int) = (130870209935306743283915206387114192299803068446636016261214977213727287547488 : Int) * 5 * 130253586279871578135039023942934410892408499116662683129355764164167133690813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082P04LogY ^ 2) * q11EdgeS004G019082P04LogH3)) = N3.frac (130870209935306743283915206387114192299803068446636016261214977213727287547488) (651267931399357890675195119714672054462042495583313415646778820820835668454065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (651267931399357890675195119714672054462042495583313415646778820820835668454065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (651267931399357890675195119714672054462042495583313415646778820820835668454065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130870209935306743283915206387114192299803068446636016261214977213727287547488 : Int) * 651267931399357890675195119714672054462042495583313415646778820820835668454065 = (130870209935306743283915206387114192299803068446636016261214977213727287547488 : Int) * 651267931399357890675195119714672054462042495583313415646778820820835668454065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082P04LogY ^ 2) * q11EdgeS004G019082P04LogH3)) = q11EdgeS004G019082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P04LogY ^ 2) 2 3 q11EdgeS004G019082P04LogH3 q11EdgeS004G019082P04LogH2 q11EdgeS004G019082P04LogH3_exact hBridge32
theorem q11EdgeS004G019082P04LogH1_exact : hsum (q11EdgeS004G019082P04LogY ^ 2) 1 5 = q11EdgeS004G019082P04LogH1 := by
  have hBridge1 : q11EdgeS004G019082P04LogY = N3.frac (194344353557) (2393367609109) := rfl
  have hInt2 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (194344353557 : Int) * (194344353557 : Int) * (5728208512332131019773881 : Int) = (37769727759488218552249 : Int) * 2393367609109 * 2393367609109 := rfl
  have hBridge6 : (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) = N3.frac (37769727759488218552249) (5728208512332131019773881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P04LogY ^ 2) = (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) := pow_two q11EdgeS004G019082P04LogY
  have hBridge8 : (q11EdgeS004G019082P04LogY ^ 2) = N3.frac (37769727759488218552249) (5728208512332131019773881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P04LogH1 = N3.frac (1248475768351330346927655124544821771390263228015112638768128951031402201283913981215202896010908459267) (3730598508450740222901712822205353110586271097245270107730201219466879066232772421632123891081135276265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P04LogH2 = N3.frac (130870209935306743283915206387114192299803068446636016261214977213727287547488) (651267931399357890675195119714672054462042495583313415646778820820835668454065) := rfl
  have hInt19 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (651267931399357890675195119714672054462042495583313415646778820820835668454065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3730598508450740222901712822205353110586271097245270107730201219466879066232772421632123891081135276265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37769727759488218552249 : Int) * (130870209935306743283915206387114192299803068446636016261214977213727287547488 : Int) * (3730598508450740222901712822205353110586271097245270107730201219466879066232772421632123891081135276265 : Int) = (4942932201083605960417517143037401194839528933355936191395211209109179206323174004494932317196700512 : Int) * 5728208512332131019773881 * 651267931399357890675195119714672054462042495583313415646778820820835668454065 := rfl
  have hBridge23 : ((q11EdgeS004G019082P04LogY ^ 2) * q11EdgeS004G019082P04LogH2) = N3.frac (4942932201083605960417517143037401194839528933355936191395211209109179206323174004494932317196700512) (3730598508450740222901712822205353110586271097245270107730201219466879066232772421632123891081135276265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3730598508450740222901712822205353110586271097245270107730201219466879066232772421632123891081135276265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3730598508450740222901712822205353110586271097245270107730201219466879066232772421632123891081135276265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3730598508450740222901712822205353110586271097245270107730201219466879066232772421632123891081135276265 + (4942932201083605960417517143037401194839528933355936191395211209109179206323174004494932317196700512 : Int) * 3) * (3730598508450740222901712822205353110586271097245270107730201219466879066232772421632123891081135276265 : Int) = (1248475768351330346927655124544821771390263228015112638768128951031402201283913981215202896010908459267 : Int) * 3 * 3730598508450740222901712822205353110586271097245270107730201219466879066232772421632123891081135276265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082P04LogY ^ 2) * q11EdgeS004G019082P04LogH2)) = N3.frac (1248475768351330346927655124544821771390263228015112638768128951031402201283913981215202896010908459267) (3730598508450740222901712822205353110586271097245270107730201219466879066232772421632123891081135276265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3730598508450740222901712822205353110586271097245270107730201219466879066232772421632123891081135276265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3730598508450740222901712822205353110586271097245270107730201219466879066232772421632123891081135276265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1248475768351330346927655124544821771390263228015112638768128951031402201283913981215202896010908459267 : Int) * 3730598508450740222901712822205353110586271097245270107730201219466879066232772421632123891081135276265 = (1248475768351330346927655124544821771390263228015112638768128951031402201283913981215202896010908459267 : Int) * 3730598508450740222901712822205353110586271097245270107730201219466879066232772421632123891081135276265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082P04LogY ^ 2) * q11EdgeS004G019082P04LogH2)) = q11EdgeS004G019082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P04LogY ^ 2) 1 4 q11EdgeS004G019082P04LogH2 q11EdgeS004G019082P04LogH1 q11EdgeS004G019082P04LogH2_exact hBridge32
theorem q11EdgeS004G019082P04LogH0_exact : hsum (q11EdgeS004G019082P04LogY ^ 2) 0 6 = q11EdgeS004G019082P04LogH0 := by
  have hBridge1 : q11EdgeS004G019082P04LogY = N3.frac (194344353557) (2393367609109) := rfl
  have hInt2 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (194344353557 : Int) * (194344353557 : Int) * (5728208512332131019773881 : Int) = (37769727759488218552249 : Int) * 2393367609109 * 2393367609109 := rfl
  have hBridge6 : (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) = N3.frac (37769727759488218552249) (5728208512332131019773881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P04LogY ^ 2) = (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) := pow_two q11EdgeS004G019082P04LogY
  have hBridge8 : (q11EdgeS004G019082P04LogY ^ 2) = N3.frac (37769727759488218552249) (5728208512332131019773881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P04LogH0 = N3.frac (21416800722086029189006107493909115926738417601750691996616378240917549495035913635426411357323780613369140676134448614693975948) (21369646132201081564505032493391246610949785586014874760351229341640895153606111789891892039776579077628756707616501012766234465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P04LogH1 = N3.frac (1248475768351330346927655124544821771390263228015112638768128951031402201283913981215202896010908459267) (3730598508450740222901712822205353110586271097245270107730201219466879066232772421632123891081135276265) := rfl
  have hInt19 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3730598508450740222901712822205353110586271097245270107730201219466879066232772421632123891081135276265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21369646132201081564505032493391246610949785586014874760351229341640895153606111789891892039776579077628756707616501012766234465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (37769727759488218552249 : Int) * (1248475768351330346927655124544821771390263228015112638768128951031402201283913981215202896010908459267 : Int) * (21369646132201081564505032493391246610949785586014874760351229341640895153606111789891892039776579077628756707616501012766234465 : Int) = (47154589884947624501075000517869315788632015735817236265148899276654341429801845534519317547201535740383968517947601927741483 : Int) * 5728208512332131019773881 * 3730598508450740222901712822205353110586271097245270107730201219466879066232772421632123891081135276265 := rfl
  have hBridge23 : ((q11EdgeS004G019082P04LogY ^ 2) * q11EdgeS004G019082P04LogH1) = N3.frac (47154589884947624501075000517869315788632015735817236265148899276654341429801845534519317547201535740383968517947601927741483) (21369646132201081564505032493391246610949785586014874760351229341640895153606111789891892039776579077628756707616501012766234465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21369646132201081564505032493391246610949785586014874760351229341640895153606111789891892039776579077628756707616501012766234465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21369646132201081564505032493391246610949785586014874760351229341640895153606111789891892039776579077628756707616501012766234465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21369646132201081564505032493391246610949785586014874760351229341640895153606111789891892039776579077628756707616501012766234465 + (47154589884947624501075000517869315788632015735817236265148899276654341429801845534519317547201535740383968517947601927741483 : Int) * 1) * (21369646132201081564505032493391246610949785586014874760351229341640895153606111789891892039776579077628756707616501012766234465 : Int) = (21416800722086029189006107493909115926738417601750691996616378240917549495035913635426411357323780613369140676134448614693975948 : Int) * 1 * 21369646132201081564505032493391246610949785586014874760351229341640895153606111789891892039776579077628756707616501012766234465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082P04LogY ^ 2) * q11EdgeS004G019082P04LogH1)) = N3.frac (21416800722086029189006107493909115926738417601750691996616378240917549495035913635426411357323780613369140676134448614693975948) (21369646132201081564505032493391246610949785586014874760351229341640895153606111789891892039776579077628756707616501012766234465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21369646132201081564505032493391246610949785586014874760351229341640895153606111789891892039776579077628756707616501012766234465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21369646132201081564505032493391246610949785586014874760351229341640895153606111789891892039776579077628756707616501012766234465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21416800722086029189006107493909115926738417601750691996616378240917549495035913635426411357323780613369140676134448614693975948 : Int) * 21369646132201081564505032493391246610949785586014874760351229341640895153606111789891892039776579077628756707616501012766234465 = (21416800722086029189006107493909115926738417601750691996616378240917549495035913635426411357323780613369140676134448614693975948 : Int) * 21369646132201081564505032493391246610949785586014874760351229341640895153606111789891892039776579077628756707616501012766234465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082P04LogY ^ 2) * q11EdgeS004G019082P04LogH1)) = q11EdgeS004G019082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P04LogY ^ 2) 0 5 q11EdgeS004G019082P04LogH1 q11EdgeS004G019082P04LogH0 q11EdgeS004G019082P04LogH1_exact hBridge32
theorem q11EdgeS004G019082P04LogP0_exact : (q11EdgeS004G019082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G019082P04LogP0 := by
  have hBridge1 : q11EdgeS004G019082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G019082P04LogP1_exact : (q11EdgeS004G019082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G019082P04LogP1 := by
  have hBridge1 : q11EdgeS004G019082P04LogP1 = N3.frac (37769727759488218552249) (5728208512332131019773881) := rfl
  have hBridge2 : q11EdgeS004G019082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082P04LogY = N3.frac (194344353557) (2393367609109) := rfl
  have hInt4 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (194344353557 : Int) * (194344353557 : Int) * (5728208512332131019773881 : Int) = (37769727759488218552249 : Int) * 2393367609109 * 2393367609109 := rfl
  have hBridge8 : (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) = N3.frac (37769727759488218552249) (5728208512332131019773881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P04LogY ^ 2) = (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) := pow_two q11EdgeS004G019082P04LogY
  have hBridge10 : (q11EdgeS004G019082P04LogY ^ 2) = N3.frac (37769727759488218552249) (5728208512332131019773881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (37769727759488218552249 : Int) * (5728208512332131019773881 : Int) = (37769727759488218552249 : Int) * 1 * 5728208512332131019773881 := rfl
  have hBridge15 : (q11EdgeS004G019082P04LogP0 * (q11EdgeS004G019082P04LogY ^ 2)) = N3.frac (37769727759488218552249) (5728208512332131019773881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37769727759488218552249 : Int) * 5728208512332131019773881 = (37769727759488218552249 : Int) * 5728208512332131019773881 := rfl
  have hBridge19 : (q11EdgeS004G019082P04LogP0 * (q11EdgeS004G019082P04LogY ^ 2)) = q11EdgeS004G019082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P04LogY ^ 2) 0 q11EdgeS004G019082P04LogP0 q11EdgeS004G019082P04LogP1 q11EdgeS004G019082P04LogP0_exact hBridge19
theorem q11EdgeS004G019082P04LogP2_exact : (q11EdgeS004G019082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G019082P04LogP2 := by
  have hBridge1 : q11EdgeS004G019082P04LogP2 = N3.frac (1426552335025854925691914051714742109542958001) (32812372760754285613246281933246182131828369802161) := rfl
  have hBridge2 : q11EdgeS004G019082P04LogP1 = N3.frac (37769727759488218552249) (5728208512332131019773881) := rfl
  have hBridge3 : q11EdgeS004G019082P04LogY = N3.frac (194344353557) (2393367609109) := rfl
  have hInt4 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (194344353557 : Int) * (194344353557 : Int) * (5728208512332131019773881 : Int) = (37769727759488218552249 : Int) * 2393367609109 * 2393367609109 := rfl
  have hBridge8 : (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) = N3.frac (37769727759488218552249) (5728208512332131019773881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P04LogY ^ 2) = (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) := pow_two q11EdgeS004G019082P04LogY
  have hBridge10 : (q11EdgeS004G019082P04LogY ^ 2) = N3.frac (37769727759488218552249) (5728208512332131019773881) := hBridge9.trans hBridge8
  have hInt11 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32812372760754285613246281933246182131828369802161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37769727759488218552249 : Int) * (37769727759488218552249 : Int) * (32812372760754285613246281933246182131828369802161 : Int) = (1426552335025854925691914051714742109542958001 : Int) * 5728208512332131019773881 * 5728208512332131019773881 := rfl
  have hBridge15 : (q11EdgeS004G019082P04LogP1 * (q11EdgeS004G019082P04LogY ^ 2)) = N3.frac (1426552335025854925691914051714742109542958001) (32812372760754285613246281933246182131828369802161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32812372760754285613246281933246182131828369802161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32812372760754285613246281933246182131828369802161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1426552335025854925691914051714742109542958001 : Int) * 32812372760754285613246281933246182131828369802161 = (1426552335025854925691914051714742109542958001 : Int) * 32812372760754285613246281933246182131828369802161 := rfl
  have hBridge19 : (q11EdgeS004G019082P04LogP1 * (q11EdgeS004G019082P04LogY ^ 2)) = q11EdgeS004G019082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P04LogY ^ 2) 1 q11EdgeS004G019082P04LogP1 q11EdgeS004G019082P04LogP2 q11EdgeS004G019082P04LogP1_exact hBridge19
theorem q11EdgeS004G019082P04LogP3_exact : (q11EdgeS004G019082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G019082P04LogP3 := by
  have hBridge1 : q11EdgeS004G019082P04LogP3 = N3.frac (53880493328588770085326521746697268357264790721992308881321231094249) (187956112957967645216506528056182411100156564381908633664294031982925156841) := rfl
  have hBridge2 : q11EdgeS004G019082P04LogP2 = N3.frac (1426552335025854925691914051714742109542958001) (32812372760754285613246281933246182131828369802161) := rfl
  have hBridge3 : q11EdgeS004G019082P04LogY = N3.frac (194344353557) (2393367609109) := rfl
  have hInt4 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (194344353557 : Int) * (194344353557 : Int) * (5728208512332131019773881 : Int) = (37769727759488218552249 : Int) * 2393367609109 * 2393367609109 := rfl
  have hBridge8 : (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) = N3.frac (37769727759488218552249) (5728208512332131019773881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P04LogY ^ 2) = (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) := pow_two q11EdgeS004G019082P04LogY
  have hBridge10 : (q11EdgeS004G019082P04LogY ^ 2) = N3.frac (37769727759488218552249) (5728208512332131019773881) := hBridge9.trans hBridge8
  have hInt11 : (32812372760754285613246281933246182131828369802161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (187956112957967645216506528056182411100156564381908633664294031982925156841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1426552335025854925691914051714742109542958001 : Int) * (37769727759488218552249 : Int) * (187956112957967645216506528056182411100156564381908633664294031982925156841 : Int) = (53880493328588770085326521746697268357264790721992308881321231094249 : Int) * 32812372760754285613246281933246182131828369802161 * 5728208512332131019773881 := rfl
  have hBridge15 : (q11EdgeS004G019082P04LogP2 * (q11EdgeS004G019082P04LogY ^ 2)) = N3.frac (53880493328588770085326521746697268357264790721992308881321231094249) (187956112957967645216506528056182411100156564381908633664294031982925156841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (187956112957967645216506528056182411100156564381908633664294031982925156841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (187956112957967645216506528056182411100156564381908633664294031982925156841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53880493328588770085326521746697268357264790721992308881321231094249 : Int) * 187956112957967645216506528056182411100156564381908633664294031982925156841 = (53880493328588770085326521746697268357264790721992308881321231094249 : Int) * 187956112957967645216506528056182411100156564381908633664294031982925156841 := rfl
  have hBridge19 : (q11EdgeS004G019082P04LogP2 * (q11EdgeS004G019082P04LogY ^ 2)) = q11EdgeS004G019082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P04LogY ^ 2) 2 q11EdgeS004G019082P04LogP2 q11EdgeS004G019082P04LogP3 q11EdgeS004G019082P04LogP2_exact hBridge19
theorem q11EdgeS004G019082P04LogP4_exact : (q11EdgeS004G019082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G019082P04LogP4 := by
  have hBridge1 : q11EdgeS004G019082P04LogP4 = N3.frac (2035051564567719034234771439368486617888471650500425415167173791143461876761131608849916001) (1076651806190689819019253339741804649519847358512343465434401506339647638162416283299314254280269921) := rfl
  have hBridge2 : q11EdgeS004G019082P04LogP3 = N3.frac (53880493328588770085326521746697268357264790721992308881321231094249) (187956112957967645216506528056182411100156564381908633664294031982925156841) := rfl
  have hBridge3 : q11EdgeS004G019082P04LogY = N3.frac (194344353557) (2393367609109) := rfl
  have hInt4 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (194344353557 : Int) * (194344353557 : Int) * (5728208512332131019773881 : Int) = (37769727759488218552249 : Int) * 2393367609109 * 2393367609109 := rfl
  have hBridge8 : (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) = N3.frac (37769727759488218552249) (5728208512332131019773881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P04LogY ^ 2) = (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) := pow_two q11EdgeS004G019082P04LogY
  have hBridge10 : (q11EdgeS004G019082P04LogY ^ 2) = N3.frac (37769727759488218552249) (5728208512332131019773881) := hBridge9.trans hBridge8
  have hInt11 : (187956112957967645216506528056182411100156564381908633664294031982925156841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1076651806190689819019253339741804649519847358512343465434401506339647638162416283299314254280269921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53880493328588770085326521746697268357264790721992308881321231094249 : Int) * (37769727759488218552249 : Int) * (1076651806190689819019253339741804649519847358512343465434401506339647638162416283299314254280269921 : Int) = (2035051564567719034234771439368486617888471650500425415167173791143461876761131608849916001 : Int) * 187956112957967645216506528056182411100156564381908633664294031982925156841 * 5728208512332131019773881 := rfl
  have hBridge15 : (q11EdgeS004G019082P04LogP3 * (q11EdgeS004G019082P04LogY ^ 2)) = N3.frac (2035051564567719034234771439368486617888471650500425415167173791143461876761131608849916001) (1076651806190689819019253339741804649519847358512343465434401506339647638162416283299314254280269921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1076651806190689819019253339741804649519847358512343465434401506339647638162416283299314254280269921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1076651806190689819019253339741804649519847358512343465434401506339647638162416283299314254280269921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2035051564567719034234771439368486617888471650500425415167173791143461876761131608849916001 : Int) * 1076651806190689819019253339741804649519847358512343465434401506339647638162416283299314254280269921 = (2035051564567719034234771439368486617888471650500425415167173791143461876761131608849916001 : Int) * 1076651806190689819019253339741804649519847358512343465434401506339647638162416283299314254280269921 := rfl
  have hBridge19 : (q11EdgeS004G019082P04LogP3 * (q11EdgeS004G019082P04LogY ^ 2)) = q11EdgeS004G019082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P04LogY ^ 2) 3 q11EdgeS004G019082P04LogP3 q11EdgeS004G019082P04LogP4 q11EdgeS004G019082P04LogP3_exact hBridge19
theorem q11EdgeS004G019082P04LogP5_exact : (q11EdgeS004G019082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G019082P04LogP5 := by
  have hBridge1 : q11EdgeS004G019082P04LogP5 = N3.frac (76863343570243308371255032288950615021186130083410104139103300777480002752684187194765246579055629904933479636249) (6167286041039273178789331166923880695800803920927813783651148439146001487332211194773994816674337396141055326873449065733401) := rfl
  have hBridge2 : q11EdgeS004G019082P04LogP4 = N3.frac (2035051564567719034234771439368486617888471650500425415167173791143461876761131608849916001) (1076651806190689819019253339741804649519847358512343465434401506339647638162416283299314254280269921) := rfl
  have hBridge3 : q11EdgeS004G019082P04LogY = N3.frac (194344353557) (2393367609109) := rfl
  have hInt4 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (194344353557 : Int) * (194344353557 : Int) * (5728208512332131019773881 : Int) = (37769727759488218552249 : Int) * 2393367609109 * 2393367609109 := rfl
  have hBridge8 : (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) = N3.frac (37769727759488218552249) (5728208512332131019773881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P04LogY ^ 2) = (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) := pow_two q11EdgeS004G019082P04LogY
  have hBridge10 : (q11EdgeS004G019082P04LogY ^ 2) = N3.frac (37769727759488218552249) (5728208512332131019773881) := hBridge9.trans hBridge8
  have hInt11 : (1076651806190689819019253339741804649519847358512343465434401506339647638162416283299314254280269921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6167286041039273178789331166923880695800803920927813783651148439146001487332211194773994816674337396141055326873449065733401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2035051564567719034234771439368486617888471650500425415167173791143461876761131608849916001 : Int) * (37769727759488218552249 : Int) * (6167286041039273178789331166923880695800803920927813783651148439146001487332211194773994816674337396141055326873449065733401 : Int) = (76863343570243308371255032288950615021186130083410104139103300777480002752684187194765246579055629904933479636249 : Int) * 1076651806190689819019253339741804649519847358512343465434401506339647638162416283299314254280269921 * 5728208512332131019773881 := rfl
  have hBridge15 : (q11EdgeS004G019082P04LogP4 * (q11EdgeS004G019082P04LogY ^ 2)) = N3.frac (76863343570243308371255032288950615021186130083410104139103300777480002752684187194765246579055629904933479636249) (6167286041039273178789331166923880695800803920927813783651148439146001487332211194773994816674337396141055326873449065733401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6167286041039273178789331166923880695800803920927813783651148439146001487332211194773994816674337396141055326873449065733401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6167286041039273178789331166923880695800803920927813783651148439146001487332211194773994816674337396141055326873449065733401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76863343570243308371255032288950615021186130083410104139103300777480002752684187194765246579055629904933479636249 : Int) * 6167286041039273178789331166923880695800803920927813783651148439146001487332211194773994816674337396141055326873449065733401 = (76863343570243308371255032288950615021186130083410104139103300777480002752684187194765246579055629904933479636249 : Int) * 6167286041039273178789331166923880695800803920927813783651148439146001487332211194773994816674337396141055326873449065733401 := rfl
  have hBridge19 : (q11EdgeS004G019082P04LogP4 * (q11EdgeS004G019082P04LogY ^ 2)) = q11EdgeS004G019082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P04LogY ^ 2) 4 q11EdgeS004G019082P04LogP4 q11EdgeS004G019082P04LogP5 q11EdgeS004G019082P04LogP4_exact hBridge19
theorem q11EdgeS004G019082P04LogP6_exact : (q11EdgeS004G019082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G019082P04LogP6 := by
  have hBridge1 : q11EdgeS004G019082P04LogP6 = N3.frac (2903107561332098960892669941562113547217083368422261240575852203399444078050090839896941281876380806101842616423514450866650409920874001) (35327500398268292951081939753776449771432201660022647597085407084229478660820587706683996697779452309320768829312321557045407890572096092904449099281) := rfl
  have hBridge2 : q11EdgeS004G019082P04LogP5 = N3.frac (76863343570243308371255032288950615021186130083410104139103300777480002752684187194765246579055629904933479636249) (6167286041039273178789331166923880695800803920927813783651148439146001487332211194773994816674337396141055326873449065733401) := rfl
  have hBridge3 : q11EdgeS004G019082P04LogY = N3.frac (194344353557) (2393367609109) := rfl
  have hInt4 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (194344353557 : Int) * (194344353557 : Int) * (5728208512332131019773881 : Int) = (37769727759488218552249 : Int) * 2393367609109 * 2393367609109 := rfl
  have hBridge8 : (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) = N3.frac (37769727759488218552249) (5728208512332131019773881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P04LogY ^ 2) = (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) := pow_two q11EdgeS004G019082P04LogY
  have hBridge10 : (q11EdgeS004G019082P04LogY ^ 2) = N3.frac (37769727759488218552249) (5728208512332131019773881) := hBridge9.trans hBridge8
  have hInt11 : (6167286041039273178789331166923880695800803920927813783651148439146001487332211194773994816674337396141055326873449065733401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35327500398268292951081939753776449771432201660022647597085407084229478660820587706683996697779452309320768829312321557045407890572096092904449099281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76863343570243308371255032288950615021186130083410104139103300777480002752684187194765246579055629904933479636249 : Int) * (37769727759488218552249 : Int) * (35327500398268292951081939753776449771432201660022647597085407084229478660820587706683996697779452309320768829312321557045407890572096092904449099281 : Int) = (2903107561332098960892669941562113547217083368422261240575852203399444078050090839896941281876380806101842616423514450866650409920874001 : Int) * 6167286041039273178789331166923880695800803920927813783651148439146001487332211194773994816674337396141055326873449065733401 * 5728208512332131019773881 := rfl
  have hBridge15 : (q11EdgeS004G019082P04LogP5 * (q11EdgeS004G019082P04LogY ^ 2)) = N3.frac (2903107561332098960892669941562113547217083368422261240575852203399444078050090839896941281876380806101842616423514450866650409920874001) (35327500398268292951081939753776449771432201660022647597085407084229478660820587706683996697779452309320768829312321557045407890572096092904449099281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35327500398268292951081939753776449771432201660022647597085407084229478660820587706683996697779452309320768829312321557045407890572096092904449099281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35327500398268292951081939753776449771432201660022647597085407084229478660820587706683996697779452309320768829312321557045407890572096092904449099281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2903107561332098960892669941562113547217083368422261240575852203399444078050090839896941281876380806101842616423514450866650409920874001 : Int) * 35327500398268292951081939753776449771432201660022647597085407084229478660820587706683996697779452309320768829312321557045407890572096092904449099281 = (2903107561332098960892669941562113547217083368422261240575852203399444078050090839896941281876380806101842616423514450866650409920874001 : Int) * 35327500398268292951081939753776449771432201660022647597085407084229478660820587706683996697779452309320768829312321557045407890572096092904449099281 := rfl
  have hBridge19 : (q11EdgeS004G019082P04LogP5 * (q11EdgeS004G019082P04LogY ^ 2)) = q11EdgeS004G019082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P04LogY ^ 2) 5 q11EdgeS004G019082P04LogP5 q11EdgeS004G019082P04LogP6 q11EdgeS004G019082P04LogP5_exact hBridge19
def q11EdgeS004G019082P04LogPositive : QI := ⟨((470540380849 : Rat) / 549755813888), ((235270190425 : Rat) / 274877906944)⟩
theorem q11EdgeS004G019082P04LogPositive_exact : logPos q11EdgeS004G019082P04LogArgument q11EdgeS004G019082P04LogK = q11EdgeS004G019082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G019082P04LogArgument q11EdgeS004G019082P04LogK q11EdgeS004G019082P04LogDown q11EdgeS004G019082P04LogUp q11EdgeS004G019082P04LogY q11EdgeS004G019082P04LogH0 q11EdgeS004G019082P04LogP6 q11EdgeS004G019082P04LogPositive
    q11EdgeS004G019082P04LogDown_exact q11EdgeS004G019082P04LogUp_exact q11EdgeS004G019082P04LogY_exact q11EdgeS004G019082P04LogH0_exact q11EdgeS004G019082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P04LogDown = N3.frac (1293855981333) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G019082P04LogUp = N3.frac (646927990667) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G019082P04LogY = N3.frac (194344353557) (2393367609109) := rfl
  have hBridge7 : q11EdgeS004G019082P04LogH0 = N3.frac (21416800722086029189006107493909115926738417601750691996616378240917549495035913635426411357323780613369140676134448614693975948) (21369646132201081564505032493391246610949785586014874760351229341640895153606111789891892039776579077628756707616501012766234465) := rfl
  have hBridge8 : q11EdgeS004G019082P04LogP6 = N3.frac (2903107561332098960892669941562113547217083368422261240575852203399444078050090839896941281876380806101842616423514450866650409920874001) (35327500398268292951081939753776449771432201660022647597085407084229478660820587706683996697779452309320768829312321557045407890572096092904449099281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1293855981333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1293855981332 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G019082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2393367609109 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2393367609108 rfl
  have hInt15 : (0 : Int) * 2393367609109 ≤ (194344353557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194344353557 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G019082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21369646132201081564505032493391246610949785586014874760351229341640895153606111789891892039776579077628756707616501012766234465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51145418870931491919663306777706164744557887427656611272491891118491997368644805074103334204824420193559409950412351599000599667821963741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (194344353557 : Int) * (21416800722086029189006107493909115926738417601750691996616378240917549495035913635426411357323780613369140676134448614693975948 : Int) * (51145418870931491919663306777706164744557887427656611272491891118491997368644805074103334204824420193559409950412351599000599667821963741685 : Int) = (4162234291592900155278424932228620449691350740249348507559823660549721963149306415975827689283453080848514596515943313641334926996166247036 : Int) * 2393367609109 * 21369646132201081564505032493391246610949785586014874760351229341640895153606111789891892039776579077628756707616501012766234465 := rfl
  have hBridge21 : (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogH0) = N3.frac (4162234291592900155278424932228620449691350740249348507559823660549721963149306415975827689283453080848514596515943313641334926996166247036) (51145418870931491919663306777706164744557887427656611272491891118491997368644805074103334204824420193559409950412351599000599667821963741685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (51145418870931491919663306777706164744557887427656611272491891118491997368644805074103334204824420193559409950412351599000599667821963741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (51145418870931491919663306777706164744557887427656611272491891118491997368644805074103334204824420193559409950412351599000599667821963741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4162234291592900155278424932228620449691350740249348507559823660549721963149306415975827689283453080848514596515943313641334926996166247036 : Int) * (51145418870931491919663306777706164744557887427656611272491891118491997368644805074103334204824420193559409950412351599000599667821963741685 : Int) = (8324468583185800310556849864457240899382701480498697015119647321099443926298612831951655378566906161697029193031886627282669853992332494072 : Int) * 1 * 51145418870931491919663306777706164744557887427656611272491891118491997368644805074103334204824420193559409950412351599000599667821963741685 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogH0)) = N3.frac (8324468583185800310556849864457240899382701480498697015119647321099443926298612831951655378566906161697029193031886627282669853992332494072) (51145418870931491919663306777706164744557887427656611272491891118491997368644805074103334204824420193559409950412351599000599667821963741685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (35327500398268292951081939753776449771432201660022647597085407084229478660820587706683996697779452309320768829312321557045407890572096092904449099281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (84551695164000629584253780043245921743122918017740344946228364710056278321945705151550514555156859022946537208768923961619968037206220728065321680334955540950629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (194344353557 : Int) * (2903107561332098960892669941562113547217083368422261240575852203399444078050090839896941281876380806101842616423514450866650409920874001 : Int) * (84551695164000629584253780043245921743122918017740344946228364710056278321945705151550514555156859022946537208768923961619968037206220728065321680334955540950629 : Int) = (564202562313525502348637363452653924096536263583000427807890854894039037201816757344898237927852147748625164395381427287727012325981317244793171557 : Int) * 2393367609109 * 35327500398268292951081939753776449771432201660022647597085407084229478660820587706683996697779452309320768829312321557045407890572096092904449099281 := rfl
  have hBridge31 : (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogP6) = N3.frac (564202562313525502348637363452653924096536263583000427807890854894039037201816757344898237927852147748625164395381427287727012325981317244793171557) (84551695164000629584253780043245921743122918017740344946228364710056278321945705151550514555156859022946537208768923961619968037206220728065321680334955540950629) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2393367609109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (194344353557 : Int) * (194344353557 : Int) * (5728208512332131019773881 : Int) = (37769727759488218552249 : Int) * 2393367609109 * 2393367609109 := rfl
  have hBridge36 : (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) = N3.frac (37769727759488218552249) (5728208512332131019773881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G019082P04LogY ^ 2) = (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogY) := pow_two q11EdgeS004G019082P04LogY
  have hBridge38 : (q11EdgeS004G019082P04LogY ^ 2) = N3.frac (37769727759488218552249) (5728208512332131019773881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5728208512332131019773881 - (37769727759488218552249 : Int) * 1) * (5728208512332131019773881 : Int) = (5690438784572642801221632 : Int) * 1 * 5728208512332131019773881 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G019082P04LogY ^ 2)) = N3.frac (5690438784572642801221632) (5728208512332131019773881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (84551695164000629584253780043245921743122918017740344946228364710056278321945705151550514555156859022946537208768923961619968037206220728065321680334955540950629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5728208512332131019773881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (83994191975862080161194407387225505860194059478640930991884926406287538894541860720183727588856482505170761110910946869220140623321772521436369784409136025305088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5690438784572642801221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (564202562313525502348637363452653924096536263583000427807890854894039037201816757344898237927852147748625164395381427287727012325981317244793171557 : Int) * 5728208512332131019773881 * (83994191975862080161194407387225505860194059478640930991884926406287538894541860720183727588856482505170761110910946869220140623321772521436369784409136025305088 : Int) = (564202562313525502348637363452653924096536263583000427807890854894039037201816757344898237927852147748625164395381427287727012325981317244793171557 : Int) * 84551695164000629584253780043245921743122918017740344946228364710056278321945705151550514555156859022946537208768923961619968037206220728065321680334955540950629 * (5690438784572642801221632 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogP6) / ((1 : Rat) - (q11EdgeS004G019082P04LogY ^ 2))) = N3.frac (564202562313525502348637363452653924096536263583000427807890854894039037201816757344898237927852147748625164395381427287727012325981317244793171557) (83994191975862080161194407387225505860194059478640930991884926406287538894541860720183727588856482505170761110910946869220140623321772521436369784409136025305088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (83994191975862080161194407387225505860194059478640930991884926406287538894541860720183727588856482505170761110910946869220140623321772521436369784409136025305088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (41997095987931040080597203693612752930097029739320465495942463203143769447270930360091863794428241252585380555455473434610070311660886260718184892204568012652544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (564202562313525502348637363452653924096536263583000427807890854894039037201816757344898237927852147748625164395381427287727012325981317244793171557 : Int) * (41997095987931040080597203693612752930097029739320465495942463203143769447270930360091863794428241252585380555455473434610070311660886260718184892204568012652544 : Int) = (564202562313525502348637363452653924096536263583000427807890854894039037201816757344898237927852147748625164395381427287727012325981317244793171557 : Int) * 1 * 83994191975862080161194407387225505860194059478640930991884926406287538894541860720183727588856482505170761110910946869220140623321772521436369784409136025305088 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogP6) / ((1 : Rat) - (q11EdgeS004G019082P04LogY ^ 2)))) = N3.frac (564202562313525502348637363452653924096536263583000427807890854894039037201816757344898237927852147748625164395381427287727012325981317244793171557) (41997095987931040080597203693612752930097029739320465495942463203143769447270930360091863794428241252585380555455473434610070311660886260718184892204568012652544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G019082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G019082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G019082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G019082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((646927990667 : Int) * 1099511627776 - (1293855981333 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G019082P04LogUp - q11EdgeS004G019082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1293855981333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1293855981333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1293855981333 : Int) = (1 : Int) * 1099511627776 * (1293855981333 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G019082P04LogUp - q11EdgeS004G019082P04LogDown) / q11EdgeS004G019082P04LogDown) = N3.frac (1) (1293855981333) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (51145418870931491919663306777706164744557887427656611272491891118491997368644805074103334204824420193559409950412351599000599667821963741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (41997095987931040080597203693612752930097029739320465495942463203143769447270930360091863794428241252585380555455473434610070311660886260718184892204568012652544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (48506645866060351293089770266122729634262069348915137647813544999631053711597924565906102682564618646736114541551071816974631209968323631129503550496276054613688320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((8324468583185800310556849864457240899382701480498697015119647321099443926298612831951655378566906161697029193031886627282669853992332494072 : Int) * 41997095987931040080597203693612752930097029739320465495942463203143769447270930360091863794428241252585380555455473434610070311660886260718184892204568012652544 - (564202562313525502348637363452653924096536263583000427807890854894039037201816757344898237927852147748625164395381427287727012325981317244793171557 : Int) * 51145418870931491919663306777706164744557887427656611272491891118491997368644805074103334204824420193559409950412351599000599667821963741685) * (48506645866060351293089770266122729634262069348915137647813544999631053711597924565906102682564618646736114541551071816974631209968323631129503550496276054613688320 : Int) = (7894979814452174241612016198022321722849706632357278786957808825589268327393329663062992126641279568060147992904309749516130381601019382603613805821371365719879249 : Int) * 51145418870931491919663306777706164744557887427656611272491891118491997368644805074103334204824420193559409950412351599000599667821963741685 * 41997095987931040080597203693612752930097029739320465495942463203143769447270930360091863794428241252585380555455473434610070311660886260718184892204568012652544 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogP6) / ((1 : Rat) - (q11EdgeS004G019082P04LogY ^ 2))))) = N3.frac (7894979814452174241612016198022321722849706632357278786957808825589268327393329663062992126641279568060147992904309749516130381601019382603613805821371365719879249) (48506645866060351293089770266122729634262069348915137647813544999631053711597924565906102682564618646736114541551071816974631209968323631129503550496276054613688320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G019082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (48506645866060351293089770266122729634262069348915137647813544999631053711597924565906102682564618646736114541551071816974631209968323631129503550496276054613688320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4625954233747515801724411989795945132662016806499017491132120609248261805686752754774675625091993202851878599314791852662528153416473734963369708108546834432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((7894979814452174241612016198022321722849706632357278786957808825589268327393329663062992126641279568060147992904309749516130381601019382603613805821371365719879249 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 48506645866060351293089770266122729634262069348915137647813544999631053711597924565906102682564618646736114541551071816974631209968323631129503550496276054613688320) * (4625954233747515801724411989795945132662016806499017491132120609248261805686752754774675625091993202851878599314791852662528153416473734963369708108546834432000000000000000000000 : Int) = (3959391082280314758155684594005394818149798360869956223764095229279206779132654942622754812088270018232147322729176471666978850173416048293453929619737200952255313559899072336769 : Int) * 48506645866060351293089770266122729634262069348915137647813544999631053711597924565906102682564618646736114541551071816974631209968323631129503550496276054613688320 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogP6) / ((1 : Rat) - (q11EdgeS004G019082P04LogY ^ 2))))) + ((q11EdgeS004G019082P04LogK : Rat) * L2.lo)) = N3.frac (3959391082280314758155684594005394818149798360869956223764095229279206779132654942622754812088270018232147322729176471666978850173416048293453929619737200952255313559899072336769) (4625954233747515801724411989795945132662016806499017491132120609248261805686752754774675625091993202851878599314791852662528153416473734963369708108546834432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (51145418870931491919663306777706164744557887427656611272491891118491997368644805074103334204824420193559409950412351599000599667821963741685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (41997095987931040080597203693612752930097029739320465495942463203143769447270930360091863794428241252585380555455473434610070311660886260718184892204568012652544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (48506645866060351293089770266122729634262069348915137647813544999631053711597924565906102682564618646736114541551071816974631209968323631129503550496276054613688320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((8324468583185800310556849864457240899382701480498697015119647321099443926298612831951655378566906161697029193031886627282669853992332494072 : Int) * 41997095987931040080597203693612752930097029739320465495942463203143769447270930360091863794428241252585380555455473434610070311660886260718184892204568012652544 + (564202562313525502348637363452653924096536263583000427807890854894039037201816757344898237927852147748625164395381427287727012325981317244793171557 : Int) * 51145418870931491919663306777706164744557887427656611272491891118491997368644805074103334204824420193559409950412351599000599667821963741685) * (48506645866060351293089770266122729634262069348915137647813544999631053711597924565906102682564618646736114541551071816974631209968323631129503550496276054613688320 : Int) = (7894979814453477549530960441932747075159282262921941785726685556577504555268134893238928323350746282989761331365609073645883712698054032002086822664206837946175919 : Int) * 51145418870931491919663306777706164744557887427656611272491891118491997368644805074103334204824420193559409950412351599000599667821963741685 * 41997095987931040080597203693612752930097029739320465495942463203143769447270930360091863794428241252585380555455473434610070311660886260718184892204568012652544 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogP6) / ((1 : Rat) - (q11EdgeS004G019082P04LogY ^ 2))))) = N3.frac (7894979814453477549530960441932747075159282262921941785726685556577504555268134893238928323350746282989761331365609073645883712698054032002086822664206837946175919) (48506645866060351293089770266122729634262069348915137647813544999631053711597924565906102682564618646736114541551071816974631209968323631129503550496276054613688320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (48506645866060351293089770266122729634262069348915137647813544999631053711597924565906102682564618646736114541551071816974631209968323631129503550496276054613688320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1293855981333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (48506645866060351293089770266122729634262069348915137647813544999631053711597924565906102682564618646736114541551071816974631209968323631129503550496276054613688320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7894979814453477549530960441932747075159282262921941785726685556577504555268134893238928323350746282989761331365609073645883712698054032002086822664206837946175919 : Int) * 1293855981333 + (1 : Int) * 48506645866060351293089770266122729634262069348915137647813544999631053711597924565906102682564618646736114541551071816974631209968323631129503550496276054613688320) * (48506645866060351293089770266122729634262069348915137647813544999631053711597924565906102682564618646736114541551071816974631209968323631129503550496276054613688320 : Int) = (7894979814490967538035002597086059870797291968645754363088713880645094975198437355453080428930875337186544955925139681529843696797409489172464857492330121902870959 : Int) * 48506645866060351293089770266122729634262069348915137647813544999631053711597924565906102682564618646736114541551071816974631209968323631129503550496276054613688320 * 1293855981333 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogP6) / ((1 : Rat) - (q11EdgeS004G019082P04LogY ^ 2))))) + ((q11EdgeS004G019082P04LogUp - q11EdgeS004G019082P04LogDown) / q11EdgeS004G019082P04LogDown)) = N3.frac (7894979814490967538035002597086059870797291968645754363088713880645094975198437355453080428930875337186544955925139681529843696797409489172464857492330121902870959) (48506645866060351293089770266122729634262069348915137647813544999631053711597924565906102682564618646736114541551071816974631209968323631129503550496276054613688320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G019082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (48506645866060351293089770266122729634262069348915137647813544999631053711597924565906102682564618646736114541551071816974631209968323631129503550496276054613688320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4625954233747515801724411989795945132662016806499017491132120609248261805686752754774675625091993202851878599314791852662528153416473734963369708108546834432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7894979814490967538035002597086059870797291968645754363088713880645094975198437355453080428930875337186544955925139681529843696797409489172464857492330121902870959 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 48506645866060351293089770266122729634262069348915137647813544999631053711597924565906102682564618646736114541551071816974631209968323631129503550496276054613688320) * (4625954233747515801724411989795945132662016806499017491132120609248261805686752754774675625091993202851878599314791852662528153416473734963369708108546834432000000000000000000000 : Int) = (3959391082284014375205044205986767508278189160063777015558411246850154596501440918783731160583867256171247880600365069409102399609788917631091419213331473548053921724733693389951 : Int) * 48506645866060351293089770266122729634262069348915137647813544999631053711597924565906102682564618646736114541551071816974631209968323631129503550496276054613688320 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogP6) / ((1 : Rat) - (q11EdgeS004G019082P04LogY ^ 2))))) + ((q11EdgeS004G019082P04LogUp - q11EdgeS004G019082P04LogDown) / q11EdgeS004G019082P04LogDown)) + ((q11EdgeS004G019082P04LogK : Rat) * L2.hi)) = N3.frac (3959391082284014375205044205986767508278189160063777015558411246850154596501440918783731160583867256171247880600365069409102399609788917631091419213331473548053921724733693389951) (4625954233747515801724411989795945132662016806499017491132120609248261805686752754774675625091993202851878599314791852662528153416473734963369708108546834432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4625954233747515801724411989795945132662016806499017491132120609248261805686752754774675625091993202851878599314791852662528153416473734963369708108546834432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (941080761698 : Int) * 4625954233747515801724411989795945132662016806499017491132120609248261805686752754774675625091993202851878599314791852662528153416473734963369708108546834432000000000000000000000 ≤ (3959391082280314758155684594005394818149798360869956223764095229279206779132654942622754812088270018232147322729176471666978850173416048293453929619737200952255313559899072336769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4607121959291762344185499192053869713329373801481416063298537636029394948125482514063524881360962552407567588543675782792995621078018045889808705183003885053914303273255246495744 rfl
  have hInt114 : (3959391082280314758155684594005394818149798360869956223764095229279206779132654942622754812088270018232147322729176471666978850173416048293453929619737200952255313559899072336769 : Int) * 1099511627776 < ((941080761698 : Int)+1) * 4625954233747515801724411989795945132662016806499017491132120609248261805686752754774675625091993202851878599314791852662528153416473734963369708108546834432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18832274455753457538912797742075419332643005017601427833582973218866857561270240711150743731030650444311010771116069869532532338455689073561002925542949378085696726744753504255 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogP6) / ((1 : Rat) - (q11EdgeS004G019082P04LogY ^ 2))))) + ((q11EdgeS004G019082P04LogK : Rat) * L2.lo))) = N3.frac (941080761698) 1099511627776 := root129_rdn_cert (941080761698 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4625954233747515801724411989795945132662016806499017491132120609248261805686752754774675625091993202851878599314791852662528153416473734963369708108546834432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((941080761700 : Int)-1) * 4625954233747515801724411989795945132662016806499017491132120609248261805686752754774675625091993202851878599314791852662528153416473734963369708108546834432000000000000000000000 < (3959391082284014375205044205986767508278189160063777015558411246850154596501440918783731160583867256171247880600365069409102399609788917631091419213331473548053921724733693389951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4048939689633475650491926316236938633726804301583986836149069269089367084154966103119617111979007291855953424562026053819608374371099436181538361391653612614432619297515530878975 rfl
  have hInt118 : (3959391082284014375205044205986767508278189160063777015558411246850154596501440918783731160583867256171247880600365069409102399609788917631091419213331473548053921724733693389951 : Int) * 1099511627776 ≤ (941080761700 : Int) * 4625954233747515801724411989795945132662016806499017491132120609248261805686752754774675625091993202851878599314791852662528153416473734963369708108546834432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 577014544114040151232485673559006498935212504915030654983051340158894721531786651655058513112985910995925174752765798842919779045374298781831346716893221817567380702484469121024 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogP6) / ((1 : Rat) - (q11EdgeS004G019082P04LogY ^ 2))))) + ((q11EdgeS004G019082P04LogUp - q11EdgeS004G019082P04LogDown) / q11EdgeS004G019082P04LogDown)) + ((q11EdgeS004G019082P04LogK : Rat) * L2.hi))) = N3.frac (941080761700) 1099511627776 := root129_rup_cert (941080761700 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G019082P04LogPositive.lo = N3.frac (470540380849) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G019082P04LogPositive.hi = N3.frac (235270190425) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (941080761698 : Int) * 549755813888 = (470540380849 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogP6) / ((1 : Rat) - (q11EdgeS004G019082P04LogY ^ 2))))) + ((q11EdgeS004G019082P04LogK : Rat) * L2.lo))) = q11EdgeS004G019082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (941080761700 : Int) * 274877906944 = (235270190425 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G019082P04LogY * q11EdgeS004G019082P04LogP6) / ((1 : Rat) - (q11EdgeS004G019082P04LogY ^ 2))))) + ((q11EdgeS004G019082P04LogUp - q11EdgeS004G019082P04LogDown) / q11EdgeS004G019082P04LogDown)) + ((q11EdgeS004G019082P04LogK : Rat) * L2.hi))) = q11EdgeS004G019082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G019082P04LogValue : QI := ⟨((470540380849 : Rat) / 549755813888), ((235270190425 : Rat) / 274877906944)⟩
theorem q11EdgeS004G019082P04LogValue_exact : logI q11EdgeS004G019082P04LogArgument = q11EdgeS004G019082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G019082P04LogArgument q11EdgeS004G019082P04LogK q11EdgeS004G019082P04LogPositive q11EdgeS004G019082P04LogValue q11EdgeS004G019082P04LogK_exact q11EdgeS004G019082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P04LogArgument = N3.frac (123656361670032714124573840818066416801801) (52541244723610238664621815283570025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (52541244723610238664621815283570025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52541244723610238664621815283570024999999 rfl
  have hInt7 : (0 : Int) * 52541244723610238664621815283570025000000 < (123656361670032714124573840818066416801801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123656361670032714124573840818066416801800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G019082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082P04LogPositive.lo = N3.frac (470540380849) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G019082P04LogPositive.hi = N3.frac (235270190425) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G019082P04LogValue.lo = N3.frac (470540380849) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G019082P04LogValue.hi = N3.frac (235270190425) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (470540380849 : Int) * 549755813888 = (470540380849 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G019082P04LogPositive.lo = q11EdgeS004G019082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (235270190425 : Int) * 274877906944 = (235270190425 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G019082P04LogPositive.hi = q11EdgeS004G019082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G019082P04AtanMagnitude : Rat := ((304977262846800004099 : Rat) / 175057792790000000000)
def q11EdgeS004G019082P04AtanReduced : Rat := ((175057792790000000000 : Rat) / 304977262846800004099)
def q11EdgeS004G019082P04AtanRatio : Rat := ((45138322733199995901 : Rat) / 785012318483600008198)
def q11EdgeS004G019082P04AtanDown : Rat := ((63222078857 : Rat) / 1099511627776)
def q11EdgeS004G019082P04AtanUp : Rat := ((31611039429 : Rat) / 549755813888)
def q11EdgeS004G019082P04AtanIndex : Nat := 2
theorem q11EdgeS004G019082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G019082P04AtanArgument = q11EdgeS004G019082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G019082P04AtanArgument = N3.frac (304977262846800004099) (175057792790000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (0 : Int) * 175057792790000000000 ≤ (304977262846800004099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 304977262846800004099 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G019082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G019082P04AtanMagnitude = N3.frac (304977262846800004099) (175057792790000000000) := rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (304977262846800004099 : Int) * 175057792790000000000 = (304977262846800004099 : Int) * 175057792790000000000 := rfl
  have hBridge11 : q11EdgeS004G019082P04AtanArgument = q11EdgeS004G019082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G019082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G019082P04AtanMagnitude = q11EdgeS004G019082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G019082P04AtanMagnitude = N3.frac (304977262846800004099) (175057792790000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (1 : Int) * 175057792790000000000 < (304977262846800004099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129919470056800004098 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G019082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (304977262846800004099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (304977262846800004099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175057792790000000000 * (304977262846800004099 : Int) = (175057792790000000000 : Int) * 1 * (304977262846800004099 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G019082P04AtanMagnitude) = N3.frac (175057792790000000000) (304977262846800004099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G019082P04AtanReduced = N3.frac (175057792790000000000) (304977262846800004099) := rfl
  have hInt14 : (304977262846800004099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (304977262846800004099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175057792790000000000 : Int) * 304977262846800004099 = (175057792790000000000 : Int) * 304977262846800004099 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G019082P04AtanMagnitude) = q11EdgeS004G019082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G019082P04AtanIndex_exact : atIdx q11EdgeS004G019082P04AtanReduced = q11EdgeS004G019082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G019082P04AtanReduced = N3.frac (175057792790000000000) (304977262846800004099) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (304977262846800004099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304977262846800004098 rfl
  have hInt12 : (1 : Int) * 304977262846800004099 ≤ (175057792790000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1095485079473199995901 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (304977262846800004099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304977262846800004098 rfl
  have hInt24 : (3 : Int) * 304977262846800004099 ≤ (175057792790000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 485530553779599987703 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (304977262846800004099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304977262846800004098 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (175057792790000000000 : Int) * 8 < (5 : Int) * 304977262846800004099 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124423971914000020494 rfl
  have hBridge37 : q11EdgeS004G019082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G019082P04AtanIndex]
theorem q11EdgeS004G019082P04AtanRatio_exact : (q11EdgeS004G019082P04AtanReduced - (q11EdgeS004G019082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G019082P04AtanReduced * ((q11EdgeS004G019082P04AtanIndex : Rat) / 4)) = q11EdgeS004G019082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G019082P04AtanReduced = N3.frac (175057792790000000000) (304977262846800004099) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G019082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G019082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G019082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G019082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (304977262846800004099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (609954525693600008198 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175057792790000000000 : Int) * 2 - (1 : Int) * 304977262846800004099) * (609954525693600008198 : Int) = (45138322733199995901 : Int) * 304977262846800004099 * 2 := rfl
  have hBridge16 : (q11EdgeS004G019082P04AtanReduced - ((q11EdgeS004G019082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (45138322733199995901) (609954525693600008198) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (304977262846800004099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (304977262846800004099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175057792790000000000 : Int) * (1 : Int) * (304977262846800004099 : Int) = (87528896395000000000 : Int) * 304977262846800004099 * 2 := rfl
  have hBridge22 : (q11EdgeS004G019082P04AtanReduced * ((q11EdgeS004G019082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (87528896395000000000) (304977262846800004099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (304977262846800004099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304977262846800004099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 304977262846800004099 + (87528896395000000000 : Int) * 1) * (304977262846800004099 : Int) = (392506159241800004099 : Int) * 1 * 304977262846800004099 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G019082P04AtanReduced * ((q11EdgeS004G019082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (392506159241800004099) (304977262846800004099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (609954525693600008198 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (304977262846800004099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (785012318483600008198 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (392506159241800004099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (45138322733199995901 : Int) * 304977262846800004099 * (785012318483600008198 : Int) = (45138322733199995901 : Int) * 609954525693600008198 * (392506159241800004099 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082P04AtanReduced - ((q11EdgeS004G019082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082P04AtanReduced * ((q11EdgeS004G019082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (45138322733199995901) (785012318483600008198) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G019082P04AtanRatio = N3.frac (45138322733199995901) (785012318483600008198) := rfl
  have hInt35 : (785012318483600008198 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (785012318483600008198 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (45138322733199995901 : Int) * 785012318483600008198 = (45138322733199995901 : Int) * 785012318483600008198 := rfl
  have hBridge38 : ((q11EdgeS004G019082P04AtanReduced - ((q11EdgeS004G019082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082P04AtanReduced * ((q11EdgeS004G019082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G019082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G019082P04AtanDown_exact : rdn q11EdgeS004G019082P04AtanRatio = q11EdgeS004G019082P04AtanDown := by
  have hBridge1 : q11EdgeS004G019082P04AtanRatio = N3.frac (45138322733199995901) (785012318483600008198) := rfl
  have hInt2 : 0 < (785012318483600008198 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (63222078857 : Int) * 785012318483600008198 ≤ (45138322733199995901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 572594470925235276490 rfl
  have hInt4 : (45138322733199995901 : Int) * 1099511627776 < ((63222078857 : Int)+1) * 785012318483600008198 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212417847558364731707 rfl
  have hBridge5 : (rdn q11EdgeS004G019082P04AtanRatio) = N3.frac (63222078857) 1099511627776 := root129_rdn_cert (63222078857 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082P04AtanDown = N3.frac (63222078857) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63222078857 : Int) * 1099511627776 = (63222078857 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G019082P04AtanRatio) = q11EdgeS004G019082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G019082P04AtanUp_exact : rup q11EdgeS004G019082P04AtanRatio = q11EdgeS004G019082P04AtanUp := by
  have hBridge1 : q11EdgeS004G019082P04AtanRatio = N3.frac (45138322733199995901) (785012318483600008198) := rfl
  have hInt2 : 0 < (785012318483600008198 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((63222078858 : Int)-1) * 785012318483600008198 < (45138322733199995901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 572594470925235276489 rfl
  have hInt4 : (45138322733199995901 : Int) * 1099511627776 ≤ (63222078858 : Int) * 785012318483600008198 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212417847558364731708 rfl
  have hBridge5 : (rup q11EdgeS004G019082P04AtanRatio) = N3.frac (63222078858) 1099511627776 := root129_rup_cert (63222078858 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082P04AtanUp = N3.frac (31611039429) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63222078858 : Int) * 549755813888 = (31611039429 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G019082P04AtanRatio) = q11EdgeS004G019082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G019082P04AtanH0 : Rat := ((1276807772457751944895769325068967960762587242446091429207741939090898591278137988258791900534021480192117091447918763046019 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G019082P04AtanH1 : Rat := ((351740355672438060635861589312329977014589382328232678192616383557680335962465736377990619106275949 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G019082P04AtanH2 : Rat := ((174505829455160513541436216212311047573222130150857867841713444262441431459 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G019082P04AtanH3 : Rat := ((144317595800046924105347197324312259177423293204639 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G019082P04AtanH4 : Rat := ((13262210734465914383929895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G019082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082P04AtanP1 : Rat := ((3997031255000726426449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G019082P04AtanP2 : Rat := ((15976258853452682123442223854685385806749601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G019082P04AtanP3 : Rat := ((63857605975232440687965555377148523175642967352603047112886596849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G019082P04AtanP4 : Rat := ((255240846952525209173682256489734521845563730086735061442511015238458309407688713659201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G019082P04AtanP5 : Rat := ((1020205642822100175944712177987678490695034657304720887276912015002586620811435383964509385932815831178607249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G019082P04AtanP6 : Rat := ((4077793840888041912354378747965407724687062843806932719065186964155448325702884454843840786818888497474947007579381554148656728801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G019082P04AtanH6_exact : hsum (-q11EdgeS004G019082P04AtanDown ^ 2) 6 0 = q11EdgeS004G019082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G019082P04AtanDown = N3.frac (63222078857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63222078857 : Int) * (63222078857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3997031255000726426449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P04AtanDown ^ 2) = (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) := pow_two q11EdgeS004G019082P04AtanDown
  have hBridge8 : (q11EdgeS004G019082P04AtanDown ^ 2) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P04AtanDown ^ 2)) = N3.frac (-3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G019082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G019082P04AtanH5_exact : hsum (-q11EdgeS004G019082P04AtanDown ^ 2) 5 1 = q11EdgeS004G019082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G019082P04AtanDown = N3.frac (63222078857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63222078857 : Int) * (63222078857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3997031255000726426449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P04AtanDown ^ 2) = (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) := pow_two q11EdgeS004G019082P04AtanDown
  have hBridge8 : (q11EdgeS004G019082P04AtanDown ^ 2) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P04AtanDown ^ 2)) = N3.frac (-3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3997031255000726426449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P04AtanDown ^ 2)) * q11EdgeS004G019082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082P04AtanDown ^ 2)) * q11EdgeS004G019082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082P04AtanDown ^ 2)) * q11EdgeS004G019082P04AtanH6)) = q11EdgeS004G019082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P04AtanDown ^ 2) 5 0 q11EdgeS004G019082P04AtanH6 q11EdgeS004G019082P04AtanH5 q11EdgeS004G019082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dd2963d6b687917a : q11EdgeS004G019082P04AtanH4 = N3.frac (13262210734465914383929895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G019082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P04AtanH4_exact : hsum (-q11EdgeS004G019082P04AtanDown ^ 2) 4 2 = q11EdgeS004G019082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G019082P04AtanDown = N3.frac (63222078857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63222078857 : Int) * (63222078857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3997031255000726426449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P04AtanDown ^ 2) = (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) := pow_two q11EdgeS004G019082P04AtanDown
  have hBridge8 : (q11EdgeS004G019082P04AtanDown ^ 2) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P04AtanDown ^ 2)) = N3.frac (-3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P04AtanH4 = N3.frac (13262210734465914383929895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd2963d6b687917a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3997031255000726426449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3997031255000726426449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P04AtanDown ^ 2)) * q11EdgeS004G019082P04AtanH5) = N3.frac (-3997031255000726426449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3997031255000726426449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13262210734465914383929895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082P04AtanDown ^ 2)) * q11EdgeS004G019082P04AtanH5)) = N3.frac (13262210734465914383929895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13262210734465914383929895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13262210734465914383929895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082P04AtanDown ^ 2)) * q11EdgeS004G019082P04AtanH5)) = q11EdgeS004G019082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P04AtanDown ^ 2) 4 1 q11EdgeS004G019082P04AtanH5 q11EdgeS004G019082P04AtanH4 q11EdgeS004G019082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_21050a4545ad018b : q11EdgeS004G019082P04AtanH3 = N3.frac (144317595800046924105347197324312259177423293204639) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G019082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P04AtanH3_exact : hsum (-q11EdgeS004G019082P04AtanDown ^ 2) 3 3 = q11EdgeS004G019082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G019082P04AtanDown = N3.frac (63222078857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63222078857 : Int) * (63222078857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3997031255000726426449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P04AtanDown ^ 2) = (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) := pow_two q11EdgeS004G019082P04AtanDown
  have hBridge8 : (q11EdgeS004G019082P04AtanDown ^ 2) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P04AtanDown ^ 2)) = N3.frac (-3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P04AtanH3 = N3.frac (144317595800046924105347197324312259177423293204639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21050a4545ad018b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P04AtanH4 = N3.frac (13262210734465914383929895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd2963d6b687917a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3997031255000726426449 : Int) * (13262210734465914383929895 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-53009470816066399545371587799965681216289792855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P04AtanDown ^ 2)) * q11EdgeS004G019082P04AtanH4) = N3.frac (-53009470816066399545371587799965681216289792855) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-53009470816066399545371587799965681216289792855 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144317595800046924105347197324312259177423293204639 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082P04AtanDown ^ 2)) * q11EdgeS004G019082P04AtanH4)) = N3.frac (144317595800046924105347197324312259177423293204639) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144317595800046924105347197324312259177423293204639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144317595800046924105347197324312259177423293204639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082P04AtanDown ^ 2)) * q11EdgeS004G019082P04AtanH4)) = q11EdgeS004G019082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P04AtanDown ^ 2) 3 2 q11EdgeS004G019082P04AtanH4 q11EdgeS004G019082P04AtanH3 q11EdgeS004G019082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5276cadd34e79e24 : q11EdgeS004G019082P04AtanH2 = N3.frac (174505829455160513541436216212311047573222130150857867841713444262441431459) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G019082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P04AtanH2_exact : hsum (-q11EdgeS004G019082P04AtanDown ^ 2) 2 4 = q11EdgeS004G019082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G019082P04AtanDown = N3.frac (63222078857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63222078857 : Int) * (63222078857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3997031255000726426449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P04AtanDown ^ 2) = (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) := pow_two q11EdgeS004G019082P04AtanDown
  have hBridge8 : (q11EdgeS004G019082P04AtanDown ^ 2) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P04AtanDown ^ 2)) = N3.frac (-3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P04AtanH2 = N3.frac (174505829455160513541436216212311047573222130150857867841713444262441431459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5276cadd34e79e24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P04AtanH3 = N3.frac (144317595800046924105347197324312259177423293204639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21050a4545ad018b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3997031255000726426449 : Int) * (144317595800046924105347197324312259177423293204639 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-82405991579907017462047272247577098739755127965681802465113933105585273 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P04AtanDown ^ 2)) * q11EdgeS004G019082P04AtanH3) = N3.frac (-82405991579907017462047272247577098739755127965681802465113933105585273) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-82405991579907017462047272247577098739755127965681802465113933105585273 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174505829455160513541436216212311047573222130150857867841713444262441431459 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082P04AtanDown ^ 2)) * q11EdgeS004G019082P04AtanH3)) = N3.frac (174505829455160513541436216212311047573222130150857867841713444262441431459) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174505829455160513541436216212311047573222130150857867841713444262441431459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174505829455160513541436216212311047573222130150857867841713444262441431459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082P04AtanDown ^ 2)) * q11EdgeS004G019082P04AtanH3)) = q11EdgeS004G019082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P04AtanDown ^ 2) 2 3 q11EdgeS004G019082P04AtanH3 q11EdgeS004G019082P04AtanH2 q11EdgeS004G019082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_280699a36a256514 : q11EdgeS004G019082P04AtanH1 = N3.frac (351740355672438060635861589312329977014589382328232678192616383557680335962465736377990619106275949) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G019082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P04AtanH1_exact : hsum (-q11EdgeS004G019082P04AtanDown ^ 2) 1 5 = q11EdgeS004G019082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G019082P04AtanDown = N3.frac (63222078857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63222078857 : Int) * (63222078857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3997031255000726426449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P04AtanDown ^ 2) = (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) := pow_two q11EdgeS004G019082P04AtanDown
  have hBridge8 : (q11EdgeS004G019082P04AtanDown ^ 2) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P04AtanDown ^ 2)) = N3.frac (-3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P04AtanH1 = N3.frac (351740355672438060635861589312329977014589382328232678192616383557680335962465736377990619106275949) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_280699a36a256514
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P04AtanH2 = N3.frac (174505829455160513541436216212311047573222130150857867841713444262441431459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5276cadd34e79e24
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3997031255000726426449 : Int) * (174505829455160513541436216212311047573222130150857867841713444262441431459 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-697505254512102959316992205646121894856863860615028848645481732985918791339954375798125238259091 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P04AtanDown ^ 2)) * q11EdgeS004G019082P04AtanH2) = N3.frac (-697505254512102959316992205646121894856863860615028848645481732985918791339954375798125238259091) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-697505254512102959316992205646121894856863860615028848645481732985918791339954375798125238259091 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351740355672438060635861589312329977014589382328232678192616383557680335962465736377990619106275949 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082P04AtanDown ^ 2)) * q11EdgeS004G019082P04AtanH2)) = N3.frac (351740355672438060635861589312329977014589382328232678192616383557680335962465736377990619106275949) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351740355672438060635861589312329977014589382328232678192616383557680335962465736377990619106275949 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351740355672438060635861589312329977014589382328232678192616383557680335962465736377990619106275949 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082P04AtanDown ^ 2)) * q11EdgeS004G019082P04AtanH2)) = q11EdgeS004G019082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P04AtanDown ^ 2) 1 4 q11EdgeS004G019082P04AtanH2 q11EdgeS004G019082P04AtanH1 q11EdgeS004G019082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5dc7873a04dc1be0 : q11EdgeS004G019082P04AtanH0 = N3.frac (1276807772457751944895769325068967960762587242446091429207741939090898591278137988258791900534021480192117091447918763046019) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G019082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P04AtanH0_exact : hsum (-q11EdgeS004G019082P04AtanDown ^ 2) 0 6 = q11EdgeS004G019082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G019082P04AtanDown = N3.frac (63222078857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63222078857 : Int) * (63222078857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3997031255000726426449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P04AtanDown ^ 2) = (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) := pow_two q11EdgeS004G019082P04AtanDown
  have hBridge8 : (q11EdgeS004G019082P04AtanDown ^ 2) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P04AtanDown ^ 2)) = N3.frac (-3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P04AtanH0 = N3.frac (1276807772457751944895769325068967960762587242446091429207741939090898591278137988258791900534021480192117091447918763046019) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5dc7873a04dc1be0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P04AtanH1 = N3.frac (351740355672438060635861589312329977014589382328232678192616383557680335962465736377990619106275949) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_280699a36a256514
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3997031255000726426449 : Int) * (351740355672438060635861589312329977014589382328232678192616383557680335962465736377990619106275949 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1405917195267806983910665072522917030617125004374209643434442396721981620198403082882549339646746368654978678591246175101 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P04AtanDown ^ 2)) * q11EdgeS004G019082P04AtanH1) = N3.frac (-1405917195267806983910665072522917030617125004374209643434442396721981620198403082882549339646746368654978678591246175101) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1405917195267806983910665072522917030617125004374209643434442396721981620198403082882549339646746368654978678591246175101 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276807772457751944895769325068967960762587242446091429207741939090898591278137988258791900534021480192117091447918763046019 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082P04AtanDown ^ 2)) * q11EdgeS004G019082P04AtanH1)) = N3.frac (1276807772457751944895769325068967960762587242446091429207741939090898591278137988258791900534021480192117091447918763046019) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276807772457751944895769325068967960762587242446091429207741939090898591278137988258791900534021480192117091447918763046019 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276807772457751944895769325068967960762587242446091429207741939090898591278137988258791900534021480192117091447918763046019 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082P04AtanDown ^ 2)) * q11EdgeS004G019082P04AtanH1)) = q11EdgeS004G019082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P04AtanDown ^ 2) 0 5 q11EdgeS004G019082P04AtanH1 q11EdgeS004G019082P04AtanH0 q11EdgeS004G019082P04AtanH1_exact hBridge33
theorem q11EdgeS004G019082P04AtanP0_exact : (q11EdgeS004G019082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G019082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G019082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5bf591ee03581331 : q11EdgeS004G019082P04AtanP1 = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G019082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P04AtanP1_exact : (q11EdgeS004G019082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G019082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G019082P04AtanP1 = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5bf591ee03581331
  have hBridge2 : q11EdgeS004G019082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082P04AtanDown = N3.frac (63222078857) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63222078857 : Int) * (63222078857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3997031255000726426449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P04AtanDown ^ 2) = (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) := pow_two q11EdgeS004G019082P04AtanDown
  have hBridge10 : (q11EdgeS004G019082P04AtanDown ^ 2) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3997031255000726426449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3997031255000726426449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P04AtanP0 * (q11EdgeS004G019082P04AtanDown ^ 2)) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3997031255000726426449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3997031255000726426449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P04AtanP0 * (q11EdgeS004G019082P04AtanDown ^ 2)) = q11EdgeS004G019082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P04AtanDown ^ 2) 0 q11EdgeS004G019082P04AtanP0 q11EdgeS004G019082P04AtanP1 q11EdgeS004G019082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e67ecfcbf93e55aa : q11EdgeS004G019082P04AtanP2 = N3.frac (15976258853452682123442223854685385806749601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G019082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P04AtanP2_exact : (q11EdgeS004G019082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G019082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G019082P04AtanP2 = N3.frac (15976258853452682123442223854685385806749601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e67ecfcbf93e55aa
  have hBridge2 : q11EdgeS004G019082P04AtanP1 = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5bf591ee03581331
  have hBridge3 : q11EdgeS004G019082P04AtanDown = N3.frac (63222078857) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63222078857 : Int) * (63222078857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3997031255000726426449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P04AtanDown ^ 2) = (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) := pow_two q11EdgeS004G019082P04AtanDown
  have hBridge10 : (q11EdgeS004G019082P04AtanDown ^ 2) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3997031255000726426449 : Int) * (3997031255000726426449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15976258853452682123442223854685385806749601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P04AtanP1 * (q11EdgeS004G019082P04AtanDown ^ 2)) = N3.frac (15976258853452682123442223854685385806749601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15976258853452682123442223854685385806749601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15976258853452682123442223854685385806749601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P04AtanP1 * (q11EdgeS004G019082P04AtanDown ^ 2)) = q11EdgeS004G019082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P04AtanDown ^ 2) 1 q11EdgeS004G019082P04AtanP1 q11EdgeS004G019082P04AtanP2 q11EdgeS004G019082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f564a21351393526 : q11EdgeS004G019082P04AtanP3 = N3.frac (63857605975232440687965555377148523175642967352603047112886596849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G019082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P04AtanP3_exact : (q11EdgeS004G019082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G019082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G019082P04AtanP3 = N3.frac (63857605975232440687965555377148523175642967352603047112886596849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f564a21351393526
  have hBridge2 : q11EdgeS004G019082P04AtanP2 = N3.frac (15976258853452682123442223854685385806749601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e67ecfcbf93e55aa
  have hBridge3 : q11EdgeS004G019082P04AtanDown = N3.frac (63222078857) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63222078857 : Int) * (63222078857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3997031255000726426449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P04AtanDown ^ 2) = (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) := pow_two q11EdgeS004G019082P04AtanDown
  have hBridge10 : (q11EdgeS004G019082P04AtanDown ^ 2) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15976258853452682123442223854685385806749601 : Int) * (3997031255000726426449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (63857605975232440687965555377148523175642967352603047112886596849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P04AtanP2 * (q11EdgeS004G019082P04AtanDown ^ 2)) = N3.frac (63857605975232440687965555377148523175642967352603047112886596849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63857605975232440687965555377148523175642967352603047112886596849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (63857605975232440687965555377148523175642967352603047112886596849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P04AtanP2 * (q11EdgeS004G019082P04AtanDown ^ 2)) = q11EdgeS004G019082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P04AtanDown ^ 2) 2 q11EdgeS004G019082P04AtanP2 q11EdgeS004G019082P04AtanP3 q11EdgeS004G019082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4f2444b2210a3ee4 : q11EdgeS004G019082P04AtanP4 = N3.frac (255240846952525209173682256489734521845563730086735061442511015238458309407688713659201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G019082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P04AtanP4_exact : (q11EdgeS004G019082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G019082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G019082P04AtanP4 = N3.frac (255240846952525209173682256489734521845563730086735061442511015238458309407688713659201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f2444b2210a3ee4
  have hBridge2 : q11EdgeS004G019082P04AtanP3 = N3.frac (63857605975232440687965555377148523175642967352603047112886596849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f564a21351393526
  have hBridge3 : q11EdgeS004G019082P04AtanDown = N3.frac (63222078857) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63222078857 : Int) * (63222078857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3997031255000726426449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P04AtanDown ^ 2) = (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) := pow_two q11EdgeS004G019082P04AtanDown
  have hBridge10 : (q11EdgeS004G019082P04AtanDown ^ 2) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63857605975232440687965555377148523175642967352603047112886596849 : Int) * (3997031255000726426449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (255240846952525209173682256489734521845563730086735061442511015238458309407688713659201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P04AtanP3 * (q11EdgeS004G019082P04AtanDown ^ 2)) = N3.frac (255240846952525209173682256489734521845563730086735061442511015238458309407688713659201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255240846952525209173682256489734521845563730086735061442511015238458309407688713659201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (255240846952525209173682256489734521845563730086735061442511015238458309407688713659201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P04AtanP3 * (q11EdgeS004G019082P04AtanDown ^ 2)) = q11EdgeS004G019082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P04AtanDown ^ 2) 3 q11EdgeS004G019082P04AtanP3 q11EdgeS004G019082P04AtanP4 q11EdgeS004G019082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_463e26af8440a691 : q11EdgeS004G019082P04AtanP5 = N3.frac (1020205642822100175944712177987678490695034657304720887276912015002586620811435383964509385932815831178607249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G019082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P04AtanP5_exact : (q11EdgeS004G019082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G019082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G019082P04AtanP5 = N3.frac (1020205642822100175944712177987678490695034657304720887276912015002586620811435383964509385932815831178607249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_463e26af8440a691
  have hBridge2 : q11EdgeS004G019082P04AtanP4 = N3.frac (255240846952525209173682256489734521845563730086735061442511015238458309407688713659201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f2444b2210a3ee4
  have hBridge3 : q11EdgeS004G019082P04AtanDown = N3.frac (63222078857) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63222078857 : Int) * (63222078857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3997031255000726426449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P04AtanDown ^ 2) = (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) := pow_two q11EdgeS004G019082P04AtanDown
  have hBridge10 : (q11EdgeS004G019082P04AtanDown ^ 2) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (255240846952525209173682256489734521845563730086735061442511015238458309407688713659201 : Int) * (3997031255000726426449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1020205642822100175944712177987678490695034657304720887276912015002586620811435383964509385932815831178607249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P04AtanP4 * (q11EdgeS004G019082P04AtanDown ^ 2)) = N3.frac (1020205642822100175944712177987678490695034657304720887276912015002586620811435383964509385932815831178607249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1020205642822100175944712177987678490695034657304720887276912015002586620811435383964509385932815831178607249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1020205642822100175944712177987678490695034657304720887276912015002586620811435383964509385932815831178607249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P04AtanP4 * (q11EdgeS004G019082P04AtanDown ^ 2)) = q11EdgeS004G019082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P04AtanDown ^ 2) 4 q11EdgeS004G019082P04AtanP4 q11EdgeS004G019082P04AtanP5 q11EdgeS004G019082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7b13b10c2aa3db2d : q11EdgeS004G019082P04AtanP6 = N3.frac (4077793840888041912354378747965407724687062843806932719065186964155448325702884454843840786818888497474947007579381554148656728801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G019082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P04AtanP6_exact : (q11EdgeS004G019082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G019082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G019082P04AtanP6 = N3.frac (4077793840888041912354378747965407724687062843806932719065186964155448325702884454843840786818888497474947007579381554148656728801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7b13b10c2aa3db2d
  have hBridge2 : q11EdgeS004G019082P04AtanP5 = N3.frac (1020205642822100175944712177987678490695034657304720887276912015002586620811435383964509385932815831178607249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_463e26af8440a691
  have hBridge3 : q11EdgeS004G019082P04AtanDown = N3.frac (63222078857) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63222078857 : Int) * (63222078857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3997031255000726426449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P04AtanDown ^ 2) = (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanDown) := pow_two q11EdgeS004G019082P04AtanDown
  have hBridge10 : (q11EdgeS004G019082P04AtanDown ^ 2) = N3.frac (3997031255000726426449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1020205642822100175944712177987678490695034657304720887276912015002586620811435383964509385932815831178607249 : Int) * (3997031255000726426449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4077793840888041912354378747965407724687062843806932719065186964155448325702884454843840786818888497474947007579381554148656728801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P04AtanP5 * (q11EdgeS004G019082P04AtanDown ^ 2)) = N3.frac (4077793840888041912354378747965407724687062843806932719065186964155448325702884454843840786818888497474947007579381554148656728801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4077793840888041912354378747965407724687062843806932719065186964155448325702884454843840786818888497474947007579381554148656728801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4077793840888041912354378747965407724687062843806932719065186964155448325702884454843840786818888497474947007579381554148656728801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P04AtanP5 * (q11EdgeS004G019082P04AtanDown ^ 2)) = q11EdgeS004G019082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P04AtanDown ^ 2) 5 q11EdgeS004G019082P04AtanP5 q11EdgeS004G019082P04AtanP6 q11EdgeS004G019082P04AtanP5_exact hBridge19
def q11EdgeS004G019082P04AtanSeries : QI := ⟨((1268636771530879679900849513444846663672896220855021021422498517834076669850010836506812852277551870098705071750235720208638111252747616025932965103531760055289 : Rat) / (6435 * 2 ^ 520)), ((1268636771550968387050670656954356966124334821815309374009756038477664048437550899217462633281643186803708909151177023317236007000118754390244482011157947190279 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G019082P04AtanShifted : QI := ⟨((1097626405989237475238934936427259664696866441736896032130630507422398199888198017153542703783029884829260948131151308217596080128528292839074906018328677506998189665880791209 : Rat) / (613689422607421875 * 2 ^ 520)), ((219525281198230656729380093173455864732765333688514855826147119106889431232489356789369796902019819644927586603555119987391998668628503035455780857749278810353055843485504683 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS004G019082P04AtanPositive : QI := ⟨((442228232472069255555561867622698376893789889566683045827789518798042487458502118999447515889405533254691751282097825567185978915935271119032898341639719593746513291718667093 : Rat) / (122737884521484375 * 2 ^ 520)), ((2211141162362262086196307001834417379902677112388636276411309727885404954526921851767393170664028920049172662819172016180926785700471002461840646501552700765648740547658884951 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G019082P04AtanValue : QI := ⟨((577085174245 : Rat) / 549755813888), ((288542587123 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_6e07fc5b087b1b28 : q11EdgeS004G019082P04AtanSeries.lo = N3.frac (1268636771530879679900849513444846663672896220855021021422498517834076669850010836506812852277551870098705071750235720208638111252747616025932965103531760055289) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7fbdc89dedbddb9 : q11EdgeS004G019082P04AtanSeries.hi = N3.frac (1268636771550968387050670656954356966124334821815309374009756038477664048437550899217462633281643186803708909151177023317236007000118754390244482011157947190279) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P04AtanSeries_exact : atser q11EdgeS004G019082P04AtanRatio = q11EdgeS004G019082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G019082P04AtanRatio q11EdgeS004G019082P04AtanDown q11EdgeS004G019082P04AtanUp q11EdgeS004G019082P04AtanH0 q11EdgeS004G019082P04AtanP6 q11EdgeS004G019082P04AtanSeries
    q11EdgeS004G019082P04AtanDown_exact q11EdgeS004G019082P04AtanUp_exact q11EdgeS004G019082P04AtanH0_exact q11EdgeS004G019082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P04AtanDown = N3.frac (63222078857) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G019082P04AtanUp = N3.frac (31611039429) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G019082P04AtanH0 = N3.frac (1276807772457751944895769325068967960762587242446091429207741939090898591278137988258791900534021480192117091447918763046019) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5dc7873a04dc1be0
  have hBridge7 : q11EdgeS004G019082P04AtanP6 = N3.frac (4077793840888041912354378747965407724687062843806932719065186964155448325702884454843840786818888497474947007579381554148656728801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7b13b10c2aa3db2d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (63222078857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63222078857 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G019082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (63222078857 : Int) * (1276807772457751944895769325068967960762587242446091429207741939090898591278137988258791900534021480192117091447918763046019 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (80722441675554506161145446915191959378938772497268969908803693908110881628776652313824681659114806432037890265297800345825310737920283 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanH0) = N3.frac (80722441675554506161145446915191959378938772497268969908803693908110881628776652313824681659114806432037890265297800345825310737920283) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (63222078857 : Int) * (4077793840888041912354378747965407724687062843806932719065186964155448325702884454843840786818888497474947007579381554148656728801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (257806603771212696691189615733113935478322432758876574448032677571284186453776380956496757845016694764451345095079837303677591208880485060457 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanP6) = N3.frac (257806603771212696691189615733113935478322432758876574448032677571284186453776380956496757845016694764451345095079837303677591208880485060457) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (257806603771212696691189615733113935478322432758876574448032677571284186453776380956496757845016694764451345095079837303677591208880485060457 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (257806603771212696691189615733113935478322432758876574448032677571284186453776380956496757845016694764451345095079837303677591208880485060457 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanP6) / (13 : Rat)) = N3.frac (257806603771212696691189615733113935478322432758876574448032677571284186453776380956496757845016694764451345095079837303677591208880485060457) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((80722441675554506161145446915191959378938772497268969908803693908110881628776652313824681659114806432037890265297800345825310737920283 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (257806603771212696691189615733113935478322432758876574448032677571284186453776380956496757845016694764451345095079837303677591208880485060457 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1268636771530879679900849513444846663672896220855021021422498517834076669850010836506812852277551870098705071750235720208638111252747616025932965103531760055289 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanH0) - ((q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanP6) / (13 : Rat))) = N3.frac (1268636771530879679900849513444846663672896220855021021422498517834076669850010836506812852277551870098705071750235720208638111252747616025932965103531760055289) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((80722441675554506161145446915191959378938772497268969908803693908110881628776652313824681659114806432037890265297800345825310737920283 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (257806603771212696691189615733113935478322432758876574448032677571284186453776380956496757845016694764451345095079837303677591208880485060457 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1268636771530879935129387246945416387950615796637817144961706949121885373402361632078157441516169017030495338316763537015469755381786546666748261895211969907719 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanH0) + ((q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanP6) / (13 : Rat))) = N3.frac (1268636771530879935129387246945416387950615796637817144961706949121885373402361632078157441516169017030495338316763537015469755381786546666748261895211969907719) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31611039429 : Int) * 1099511627776 - (63222078857 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G019082P04AtanUp - q11EdgeS004G019082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1268636771530879935129387246945416387950615796637817144961706949121885373402361632078157441516169017030495338316763537015469755381786546666748261895211969907719 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1268636771550968387050670656954356966124334821815309374009756038477664048437550899217462633281643186803708909151177023317236007000118754390244482011157947190279 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanH0) + ((q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G019082P04AtanUp - q11EdgeS004G019082P04AtanDown)) = N3.frac (1268636771550968387050670656954356966124334821815309374009756038477664048437550899217462633281643186803708909151177023317236007000118754390244482011157947190279) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G019082P04AtanSeries.lo = N3.frac (1268636771530879679900849513444846663672896220855021021422498517834076669850010836506812852277551870098705071750235720208638111252747616025932965103531760055289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e07fc5b087b1b28
  have hBridge52 : q11EdgeS004G019082P04AtanSeries.hi = N3.frac (1268636771550968387050670656954356966124334821815309374009756038477664048437550899217462633281643186803708909151177023317236007000118754390244482011157947190279) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7fbdc89dedbddb9
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1268636771530879679900849513444846663672896220855021021422498517834076669850010836506812852277551870098705071750235720208638111252747616025932965103531760055289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1268636771530879679900849513444846663672896220855021021422498517834076669850010836506812852277551870098705071750235720208638111252747616025932965103531760055289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanH0) - ((q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanP6) / (13 : Rat))) = q11EdgeS004G019082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1268636771550968387050670656954356966124334821815309374009756038477664048437550899217462633281643186803708909151177023317236007000118754390244482011157947190279 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1268636771550968387050670656954356966124334821815309374009756038477664048437550899217462633281643186803708909151177023317236007000118754390244482011157947190279 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanH0) + ((q11EdgeS004G019082P04AtanDown * q11EdgeS004G019082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G019082P04AtanUp - q11EdgeS004G019082P04AtanDown)) = q11EdgeS004G019082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ccf85292fda856c0 : q11EdgeS004G019082P04AtanShifted.lo = N3.frac (1097626405989237475238934936427259664696866441736896032130630507422398199888198017153542703783029884829260948131151308217596080128528292839074906018328677506998189665880791209) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bae7a60db87a3c22 : q11EdgeS004G019082P04AtanShifted.hi = N3.frac (219525281198230656729380093173455864732765333688514855826147119106889431232489356789369796902019819644927586603555119987391998668628503035455780857749278810353055843485504683) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P04AtanShifted_exact : atanS q11EdgeS004G019082P04AtanReduced = q11EdgeS004G019082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G019082P04AtanReduced q11EdgeS004G019082P04AtanRatio q11EdgeS004G019082P04AtanIndex q11EdgeS004G019082P04AtanSeries q11EdgeS004G019082P04AtanShifted
    q11EdgeS004G019082P04AtanIndex_exact q11EdgeS004G019082P04AtanRatio_exact q11EdgeS004G019082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G019082P04AtanSeries.lo = N3.frac (1268636771530879679900849513444846663672896220855021021422498517834076669850010836506812852277551870098705071750235720208638111252747616025932965103531760055289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e07fc5b087b1b28
  have hBridge9 : q11EdgeS004G019082P04AtanSeries.hi = N3.frac (1268636771550968387050670656954356966124334821815309374009756038477664048437550899217462633281643186803708909151177023317236007000118754390244482011157947190279) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7fbdc89dedbddb9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1268636771530879679900849513444846663672896220855021021422498517834076669850010836506812852277551870098705071750235720208638111252747616025932965103531760055289 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1097626405989237475238934936427259664696866441736896032130630507422398199888198017153542703783029884829260948131151308217596080128528292839074906018328677506998189665880791209 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G019082P04AtanSeries.lo) = N3.frac (1097626405989237475238934936427259664696866441736896032130630507422398199888198017153542703783029884829260948131151308217596080128528292839074906018328677506998189665880791209) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1268636771550968387050670656954356966124334821815309374009756038477664048437550899217462633281643186803708909151177023317236007000118754390244482011157947190279 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (219525281198230656729380093173455864732765333688514855826147119106889431232489356789369796902019819644927586603555119987391998668628503035455780857749278810353055843485504683 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G019082P04AtanSeries.hi) = N3.frac (219525281198230656729380093173455864732765333688514855826147119106889431232489356789369796902019819644927586603555119987391998668628503035455780857749278810353055843485504683) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G019082P04AtanShifted.lo = N3.frac (1097626405989237475238934936427259664696866441736896032130630507422398199888198017153542703783029884829260948131151308217596080128528292839074906018328677506998189665880791209) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccf85292fda856c0
  have hBridge21 : q11EdgeS004G019082P04AtanShifted.hi = N3.frac (219525281198230656729380093173455864732765333688514855826147119106889431232489356789369796902019819644927586603555119987391998668628503035455780857749278810353055843485504683) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bae7a60db87a3c22
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1097626405989237475238934936427259664696866441736896032130630507422398199888198017153542703783029884829260948131151308217596080128528292839074906018328677506998189665880791209 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1097626405989237475238934936427259664696866441736896032130630507422398199888198017153542703783029884829260948131151308217596080128528292839074906018328677506998189665880791209 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G019082P04AtanSeries.lo) = q11EdgeS004G019082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (219525281198230656729380093173455864732765333688514855826147119106889431232489356789369796902019819644927586603555119987391998668628503035455780857749278810353055843485504683 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (219525281198230656729380093173455864732765333688514855826147119106889431232489356789369796902019819644927586603555119987391998668628503035455780857749278810353055843485504683 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G019082P04AtanSeries.hi) = q11EdgeS004G019082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G019082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_865552be08377958 : q11EdgeS004G019082P04AtanPositive.lo = N3.frac (442228232472069255555561867622698376893789889566683045827789518798042487458502118999447515889405533254691751282097825567185978915935271119032898341639719593746513291718667093) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4de8b636f3b84354 : q11EdgeS004G019082P04AtanPositive.hi = N3.frac (2211141162362262086196307001834417379902677112388636276411309727885404954526921851767393170664028920049172662819172016180926785700471002461840646501552700765648740547658884951) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P04AtanPositive_exact : atanP q11EdgeS004G019082P04AtanMagnitude = q11EdgeS004G019082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G019082P04AtanMagnitude q11EdgeS004G019082P04AtanReduced q11EdgeS004G019082P04AtanShifted q11EdgeS004G019082P04AtanPositive
    q11EdgeS004G019082P04AtanReduced_exact q11EdgeS004G019082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P04AtanMagnitude = N3.frac (304977262846800004099) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (1 : Int) * 175057792790000000000 < (304977262846800004099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129919470056800004098 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G019082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G019082P04AtanShifted.lo = N3.frac (1097626405989237475238934936427259664696866441736896032130630507422398199888198017153542703783029884829260948131151308217596080128528292839074906018328677506998189665880791209) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccf85292fda856c0
  have hBridge24 : q11EdgeS004G019082P04AtanShifted.hi = N3.frac (219525281198230656729380093173455864732765333688514855826147119106889431232489356789369796902019819644927586603555119987391998668628503035455780857749278810353055843485504683) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bae7a60db87a3c22
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) - (219525281198230656729380093173455864732765333688514855826147119106889431232489356789369796902019819644927586603555119987391998668628503035455780857749278810353055843485504683 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (442228232472069255555561867622698376893789889566683045827789518798042487458502118999447515889405533254691751282097825567185978915935271119032898341639719593746513291718667093 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082P04AtanShifted.hi) = N3.frac (442228232472069255555561867622698376893789889566683045827789518798042487458502118999447515889405533254691751282097825567185978915935271119032898341639719593746513291718667093) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (1097626405989237475238934936427259664696866441736896032130630507422398199888198017153542703783029884829260948131151308217596080128528292839074906018328677506998189665880791209 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2211141162362262086196307001834417379902677112388636276411309727885404954526921851767393170664028920049172662819172016180926785700471002461840646501552700765648740547658884951 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082P04AtanShifted.lo) = N3.frac (2211141162362262086196307001834417379902677112388636276411309727885404954526921851767393170664028920049172662819172016180926785700471002461840646501552700765648740547658884951) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G019082P04AtanPositive.lo = N3.frac (442228232472069255555561867622698376893789889566683045827789518798042487458502118999447515889405533254691751282097825567185978915935271119032898341639719593746513291718667093) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_865552be08377958
  have hBridge46 : q11EdgeS004G019082P04AtanPositive.hi = N3.frac (2211141162362262086196307001834417379902677112388636276411309727885404954526921851767393170664028920049172662819172016180926785700471002461840646501552700765648740547658884951) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4de8b636f3b84354
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (442228232472069255555561867622698376893789889566683045827789518798042487458502118999447515889405533254691751282097825567185978915935271119032898341639719593746513291718667093 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (442228232472069255555561867622698376893789889566683045827789518798042487458502118999447515889405533254691751282097825567185978915935271119032898341639719593746513291718667093 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082P04AtanShifted.hi) = q11EdgeS004G019082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2211141162362262086196307001834417379902677112388636276411309727885404954526921851767393170664028920049172662819172016180926785700471002461840646501552700765648740547658884951 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2211141162362262086196307001834417379902677112388636276411309727885404954526921851767393170664028920049172662819172016180926785700471002461840646501552700765648740547658884951 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082P04AtanShifted.lo) = q11EdgeS004G019082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G019082P04AtanValue_exact : atanI q11EdgeS004G019082P04AtanArgument = q11EdgeS004G019082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G019082P04AtanArgument q11EdgeS004G019082P04AtanMagnitude q11EdgeS004G019082P04AtanPositive q11EdgeS004G019082P04AtanValue
    q11EdgeS004G019082P04AtanMagnitude_exact q11EdgeS004G019082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P04AtanArgument = N3.frac (304977262846800004099) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (0 : Int) * 175057792790000000000 ≤ (304977262846800004099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 304977262846800004099 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G019082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082P04AtanPositive.lo = N3.frac (442228232472069255555561867622698376893789889566683045827789518798042487458502118999447515889405533254691751282097825567185978915935271119032898341639719593746513291718667093) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_865552be08377958
  have hBridge10 : q11EdgeS004G019082P04AtanPositive.hi = N3.frac (2211141162362262086196307001834417379902677112388636276411309727885404954526921851767393170664028920049172662819172016180926785700471002461840646501552700765648740547658884951) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4de8b636f3b84354
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1154170348490 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (442228232472069255555561867622698376893789889566683045827789518798042487458502118999447515889405533254691751282097825567185978915935271119032898341639719593746513291718667093 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 405614521943398416458524687908811727647406171562456645295417572662702824219120371113834677561339568790271043732653276011381863773586626408866251847073971702011596069475975168 rfl
  have hInt13 : (442228232472069255555561867622698376893789889566683045827789518798042487458502118999447515889405533254691751282097825567185978915935271119032898341639719593746513291718667093 : Int) * 1099511627776 < ((1154170348490 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15670849292835042212172826072900283242875659763285793111082026411269595378161244099642183321004296235048072514563705127504397143868823677097129653678719497988403930524024831 rfl
  have hBridge14 : (rdn q11EdgeS004G019082P04AtanPositive.lo) = N3.frac (1154170348490) 1099511627776 := root129_rdn_cert (1154170348490 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1154170348492 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2211141162362262086196307001834417379902677112388636276411309727885404954526921851767393170664028920049172662819172016180926785700471002461840646501552700765648740547658884951 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2028099386265155255186988347192658170379614427113905690092577873246106715480868175294486467763041770715400501831971896246841233286852889099828824736943328200714298463119998975 rfl
  have hInt17 : (2211141162362262086196307001834417379902677112388636276411309727885404954526921851767393170664028920049172662819172016180926785700471002461840646501552700765648740547658884951 : Int) * 1099511627776 ≤ (1154170348492 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 78327469916012038166499222715901884071794729514806501939920122123755382505539900772897836648677554411195079404113009447590071300424361329988082766820127799285701536880001024 rfl
  have hBridge18 : (rup q11EdgeS004G019082P04AtanPositive.hi) = N3.frac (1154170348492) 1099511627776 := root129_rup_cert (1154170348492 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G019082P04AtanValue.lo = N3.frac (577085174245) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G019082P04AtanValue.hi = N3.frac (288542587123) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154170348490 : Int) * 549755813888 = (577085174245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G019082P04AtanPositive.lo) = q11EdgeS004G019082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1154170348492 : Int) * 274877906944 = (288542587123 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G019082P04AtanPositive.hi) = q11EdgeS004G019082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G019082P04 : EV := ⟨⟨((22303113295 : Rat) / 549755813888), ((22303113297 : Rat) / 549755813888)⟩, ⟨((470540380849 : Rat) / 1099511627776), ((235270190425 : Rat) / 549755813888)⟩, ⟨((577085174245 : Rat) / 549755813888), ((288542587123 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G019082P04AtU_exact : edge q11EdgeS004G019082P04U q11EdgeS004G019082Y = q11EdgeS004G019082P04 := by
  refine q11Edge082_exact q11EdgeS004G019082P04U q11EdgeS004G019082Y q11EdgeS004G019082P04LogArgument q11EdgeS004G019082P04AtanArgument q11EdgeS004G019082P04LogValue q11EdgeS004G019082P04AtanValue q11EdgeS004G019082P04
    q11EdgeS004G019082P04LogArgument_exact q11EdgeS004G019082P04AtanArgument_exact q11EdgeS004G019082P04LogValue_exact q11EdgeS004G019082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P04U = N3.frac (304977262846800004099) (229218770443457005000) := rfl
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
  have hInt18 : (0 : Int) * 229218770443457005000 ≤ (304977262846800004099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 304977262846800004099 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G019082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (45843754088691401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45843754088691400 rfl
  have hInt22 : (0 : Int) * 45843754088691401 ≤ (35011558558000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35011558558000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G019082P04LogValue.lo = N3.frac (470540380849) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G019082P04LogValue.hi = N3.frac (235270190425) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (470540380849 : Int) * (1099511627776 : Int) = (470540380849 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P04LogValue.lo) = N3.frac (470540380849) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (235270190425 : Int) * (549755813888 : Int) = (235270190425 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P04LogValue.hi) = N3.frac (235270190425) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G019082P04AtanValue.lo = N3.frac (577085174245) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G019082P04AtanValue.hi = N3.frac (288542587123) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((470540380849 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-628971246927 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P04LogValue.lo) - (1 : Rat)) = N3.frac (-628971246927) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (252028703407098688936219770880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (304977262846800004099 : Int) * (-628971246927 : Int) * (252028703407098688936219770880000 : Int) = (-191821929297135228349936741153773 : Int) * 229218770443457005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P04LogValue.lo) - (1 : Rat))) = N3.frac (-191821929297135228349936741153773) (252028703407098688936219770880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (196897424536795850731421696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35011558558000000 : Int) * (577085174245 : Int) * (196897424536795850731421696 : Int) = (157848838836191022958671875 : Int) * 45843754088691401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G019082Y * q11EdgeS004G019082P04AtanValue.lo) = N3.frac (157848838836191022958671875) (196897424536795850731421696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (252028703407098688936219770880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (196897424536795850731421696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (252028703407098688936219770880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-191821929297135228349936741153773 : Int) * 196897424536795850731421696 + (157848838836191022958671875 : Int) * 252028703407098688936219770880000) * (252028703407098688936219770880000 : Int) = (10224584413189281037163258846227 : Int) * 252028703407098688936219770880000 * 196897424536795850731421696 := rfl
  have hBridge57 : ((q11EdgeS004G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P04AtanValue.lo)) = N3.frac (10224584413189281037163258846227) (252028703407098688936219770880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((235270190425 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-314485623463 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P04LogValue.hi) - (1 : Rat)) = N3.frac (-314485623463) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (126014351703549344468109885440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (304977262846800004099 : Int) * (-314485623463 : Int) * (126014351703549344468109885440000 : Int) = (-95910964648415125543544970574837 : Int) * 229218770443457005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P04LogValue.hi) - (1 : Rat))) = N3.frac (-95910964648415125543544970574837) (126014351703549344468109885440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (98448712268397925365710848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35011558558000000 : Int) * (288542587123 : Int) * (98448712268397925365710848 : Int) = (78924419418232275379953125 : Int) * 45843754088691401 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G019082Y * q11EdgeS004G019082P04AtanValue.hi) = N3.frac (78924419418232275379953125) (98448712268397925365710848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (126014351703549344468109885440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (98448712268397925365710848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (126014351703549344468109885440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-95910964648415125543544970574837 : Int) * 98448712268397925365710848 + (78924419418232275379953125 : Int) * 126014351703549344468109885440000) * (126014351703549344468109885440000 : Int) = (5112292206922186942795029425163 : Int) * 126014351703549344468109885440000 * 98448712268397925365710848 := rfl
  have hBridge77 : ((q11EdgeS004G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P04AtanValue.hi)) = N3.frac (5112292206922186942795029425163) (126014351703549344468109885440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (252028703407098688936219770880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (44606226590 : Int) * 252028703407098688936219770880000 ≤ (10224584413189281037163258846227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117915023585559125564716746801152 rfl
  have hInt80 : (10224584413189281037163258846227 : Int) * 1099511627776 < ((44606226590 : Int)+1) * 252028703407098688936219770880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134113679821539563371503024078847 rfl
  have hBridge81 : (rdn ((q11EdgeS004G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P04AtanValue.lo))) = N3.frac (44606226590) 1099511627776 := root129_rdn_cert (44606226590 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (126014351703549344468109885440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((44606226594 : Int)-1) * 126014351703549344468109885440000 < (5112292206922186942795029425163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41055558741215186022876198207487 rfl
  have hInt84 : (5112292206922186942795029425163 : Int) * 1099511627776 ≤ (44606226594 : Int) * 126014351703549344468109885440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84958792962334158445233687232512 rfl
  have hBridge85 : (rup ((q11EdgeS004G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P04AtanValue.hi))) = N3.frac (44606226594) 1099511627776 := root129_rup_cert (44606226594 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G019082P04.g.lo = N3.frac (22303113295) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (44606226590 : Int) * 549755813888 = (22303113295 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P04AtanValue.lo))) = q11EdgeS004G019082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G019082P04.g.hi = N3.frac (22303113297) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (44606226594 : Int) * 549755813888 = (22303113297 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P04AtanValue.hi))) = q11EdgeS004G019082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G019082P04.l.lo = N3.frac (470540380849) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (470540380849 : Int) * 1099511627776 = (470540380849 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P04LogValue.lo) = q11EdgeS004G019082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G019082P04.l.hi = N3.frac (235270190425) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (235270190425 : Int) * 549755813888 = (235270190425 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P04LogValue.hi) = q11EdgeS004G019082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G019082P04.a.lo = N3.frac (577085174245) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (577085174245 : Int) * 549755813888 = (577085174245 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G019082P04AtanValue.lo = q11EdgeS004G019082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G019082P04.a.hi = N3.frac (288542587123) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (288542587123 : Int) * 274877906944 = (288542587123 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G019082P04AtanValue.hi = q11EdgeS004G019082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G019082P04_exact : edge (q11EdgeS004G019082X - pinnedEdge 4) q11EdgeS004G019082Y = q11EdgeS004G019082P04 := by
  rw [q11EdgeS004G019082P04U_exact]
  exact q11EdgeS004G019082P04AtU_exact

end Li2Lean.P0.Q11Data
end
