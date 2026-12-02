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
def q11EdgeS004G019082P06U : Rat := ((247672570235935752849 : Rat) / 229218770443457005000)
def q11EdgeS004G019082P06LogArgument : Rat := ((91986932863781104565758983332424411616801 : Rat) / 52541244723610238664621815283570025000000)
def q11EdgeS004G019082P06AtanArgument : Rat := ((247672570235935752849 : Rat) / 175057792790000000000)
theorem q11EdgeS004G019082P06U_exact : q11EdgeS004G019082X - pinnedEdge 6 = q11EdgeS004G019082P06U := by
  have hBridge1 : q11EdgeS004G019082X = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((476891340679392757849 : Int) * 32 - (32 : Int) * 229218770443457005000) * (229218770443457005000 : Int) = (247672570235935752849 : Int) * 229218770443457005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G019082X - pinnedEdge 6) = N3.frac (247672570235935752849) (229218770443457005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G019082P06U = N3.frac (247672570235935752849) (229218770443457005000) := rfl
  have hInt9 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (247672570235935752849 : Int) * 229218770443457005000 = (247672570235935752849 : Int) * 229218770443457005000 := rfl
  have hBridge12 : (q11EdgeS004G019082X - pinnedEdge 6) = q11EdgeS004G019082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G019082P06LogArgument_exact : q11EdgeS004G019082P06U ^ 2 + q11EdgeS004G019082Y ^ 2 = q11EdgeS004G019082P06LogArgument := by
  have hBridge1 : q11EdgeS004G019082P06U = N3.frac (247672570235935752849) (229218770443457005000) := rfl
  have hInt2 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (247672570235935752849 : Int) * (247672570235935752849 : Int) * (52541244723610238664621815283570025000000 : Int) = (61341702047274528581658983332424411616801 : Int) * 229218770443457005000 * 229218770443457005000 := rfl
  have hBridge6 : (q11EdgeS004G019082P06U * q11EdgeS004G019082P06U) = N3.frac (61341702047274528581658983332424411616801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P06U ^ 2) = (q11EdgeS004G019082P06U * q11EdgeS004G019082P06U) := pow_two q11EdgeS004G019082P06U
  have hBridge8 : (q11EdgeS004G019082P06U ^ 2) = N3.frac (61341702047274528581658983332424411616801) (52541244723610238664621815283570025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((61341702047274528581658983332424411616801 : Int) * 2101649788944409546584872611342801 + (1225809232660263039364000000000000 : Int) * 52541244723610238664621815283570025000000) * (52541244723610238664621815283570025000000 : Int) = (91986932863781104565758983332424411616801 : Int) * 52541244723610238664621815283570025000000 * 2101649788944409546584872611342801 := rfl
  have hBridge21 : ((q11EdgeS004G019082P06U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = N3.frac (91986932863781104565758983332424411616801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G019082P06LogArgument = N3.frac (91986932863781104565758983332424411616801) (52541244723610238664621815283570025000000) := rfl
  have hInt23 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91986932863781104565758983332424411616801 : Int) * 52541244723610238664621815283570025000000 = (91986932863781104565758983332424411616801 : Int) * 52541244723610238664621815283570025000000 := rfl
  have hBridge26 : ((q11EdgeS004G019082P06U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = q11EdgeS004G019082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G019082P06AtanArgument_exact : q11EdgeS004G019082P06U / q11EdgeS004G019082Y = q11EdgeS004G019082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G019082P06U = N3.frac (247672570235935752849) (229218770443457005000) := rfl
  have hBridge2 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35011558558000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (247672570235935752849 : Int) * 45843754088691401 * (175057792790000000000 : Int) = (247672570235935752849 : Int) * 229218770443457005000 * (35011558558000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G019082P06U / q11EdgeS004G019082Y) = N3.frac (247672570235935752849) (175057792790000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G019082P06AtanArgument = N3.frac (247672570235935752849) (175057792790000000000) := rfl
  have hInt10 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247672570235935752849 : Int) * 175057792790000000000 = (247672570235935752849 : Int) * 175057792790000000000 := rfl
  have hBridge13 : (q11EdgeS004G019082P06U / q11EdgeS004G019082Y) = q11EdgeS004G019082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G019082P06LogK : Int := 1
def q11EdgeS004G019082P06LogDown : Rat := ((481244319673 : Rat) / 549755813888)
def q11EdgeS004G019082P06LogUp : Rat := ((962488639347 : Rat) / 1099511627776)
def q11EdgeS004G019082P06LogY : Rat := ((-68511494215 : Rat) / 1031000133561)
theorem q11EdgeS004G019082P06LogK_exact : logRed q11EdgeS004G019082P06LogArgument = q11EdgeS004G019082P06LogK := by
  have hBridge1 : q11EdgeS004G019082P06LogArgument = N3.frac (91986932863781104565758983332424411616801) (52541244723610238664621815283570025000000) := rfl
  have hInt2 : (52541244723610238664621815283570025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (15496085280460102782775181908062648623201 : Int) * 91986932863781104565758983332424411616801 + (-27129874136852476585522161272779790702122 : Int) * 52541244723610238664621815283570025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G019082P06LogArgument.num = (91986932863781104565758983332424411616801 : Int) ∧ q11EdgeS004G019082P06LogArgument.den = (52541244723610238664621815283570025000000 : Nat) := N3.canonical hInt2 (15496085280460102782775181908062648623201) (-27129874136852476585522161272779790702122) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 91986932863781104565758983332424411616801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91986932863781104565758983332424411616801 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91986932863781104565758983332424411616801 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (91986932863781104565758983332424411616801 : Int) * 1 * (105082489447220477329243630567140050000000 : Int) = (91986932863781104565758983332424411616801 : Int) * 52541244723610238664621815283570025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G019082P06LogArgument / pow2z (1 : Int)) = N3.frac (91986932863781104565758983332424411616801) (105082489447220477329243630567140050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (91986932863781104565758983332424411616801 : Int) * 3 ≤ (4 : Int) * 105082489447220477329243630567140050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144369159197538595619697572271286965149597 rfl
  have hBridge42 : (q11EdgeS004G019082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (105082489447220477329243630567140050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105082489447220477329243630567140049999999 rfl
  have hInt45 : (2 : Int) * 105082489447220477329243630567140050000000 ≤ (91986932863781104565758983332424411616801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65795819696902359038789688862993134850403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G019082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G019082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G019082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91986932863781104565758983332424411616801 : Int) - (Nat.log2 52541244723610238664621815283570025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G019082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G019082P06LogDown_exact : rdn (q11EdgeS004G019082P06LogArgument / pow2z q11EdgeS004G019082P06LogK) = q11EdgeS004G019082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G019082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G019082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P06LogArgument = N3.frac (91986932863781104565758983332424411616801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (105082489447220477329243630567140050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91986932863781104565758983332424411616801 : Int) * 1 * (105082489447220477329243630567140050000000 : Int) = (91986932863781104565758983332424411616801 : Int) * 52541244723610238664621815283570025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P06LogArgument / pow2z q11EdgeS004G019082P06LogK) = N3.frac (91986932863781104565758983332424411616801) (105082489447220477329243630567140050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (105082489447220477329243630567140050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (962488639346 : Int) * 105082489447220477329243630567140050000000 ≤ (91986932863781104565758983332424411616801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31950648956583356825096714145504159864576 rfl
  have hInt18 : (91986932863781104565758983332424411616801 : Int) * 1099511627776 < ((962488639346 : Int)+1) * 105082489447220477329243630567140050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73131840490637120504146916421635890135423 rfl
  have hBridge19 : (rdn (q11EdgeS004G019082P06LogArgument / pow2z q11EdgeS004G019082P06LogK)) = N3.frac (962488639346) 1099511627776 := root129_rdn_cert (962488639346 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082P06LogDown = N3.frac (481244319673) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (962488639346 : Int) * 549755813888 = (481244319673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G019082P06LogArgument / pow2z q11EdgeS004G019082P06LogK)) = q11EdgeS004G019082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082P06LogUp_exact : rup (q11EdgeS004G019082P06LogArgument / pow2z q11EdgeS004G019082P06LogK) = q11EdgeS004G019082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G019082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G019082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P06LogArgument = N3.frac (91986932863781104565758983332424411616801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (105082489447220477329243630567140050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91986932863781104565758983332424411616801 : Int) * 1 * (105082489447220477329243630567140050000000 : Int) = (91986932863781104565758983332424411616801 : Int) * 52541244723610238664621815283570025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P06LogArgument / pow2z q11EdgeS004G019082P06LogK) = N3.frac (91986932863781104565758983332424411616801) (105082489447220477329243630567140050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (105082489447220477329243630567140050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((962488639347 : Int)-1) * 105082489447220477329243630567140050000000 < (91986932863781104565758983332424411616801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31950648956583356825096714145504159864575 rfl
  have hInt18 : (91986932863781104565758983332424411616801 : Int) * 1099511627776 ≤ (962488639347 : Int) * 105082489447220477329243630567140050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73131840490637120504146916421635890135424 rfl
  have hBridge19 : (rup (q11EdgeS004G019082P06LogArgument / pow2z q11EdgeS004G019082P06LogK)) = N3.frac (962488639347) 1099511627776 := root129_rup_cert (962488639347 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082P06LogUp = N3.frac (962488639347) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (962488639347 : Int) * 1099511627776 = (962488639347 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G019082P06LogArgument / pow2z q11EdgeS004G019082P06LogK)) = q11EdgeS004G019082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082P06LogY_exact : logCoordinate q11EdgeS004G019082P06LogDown = q11EdgeS004G019082P06LogY := by
  have hBridge1 : q11EdgeS004G019082P06LogDown = N3.frac (481244319673) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481244319673 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-68511494215 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G019082P06LogDown - (1 : Rat)) = N3.frac (-68511494215) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((481244319673 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1031000133561 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G019082P06LogDown + (1 : Rat)) = N3.frac (1031000133561) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68511494215 : Int) * 549755813888 * (1031000133561 : Int) = (-68511494215 : Int) * 549755813888 * (1031000133561 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G019082P06LogDown - (1 : Rat)) / (q11EdgeS004G019082P06LogDown + (1 : Rat))) = N3.frac (-68511494215) (1031000133561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G019082P06LogDown = ((q11EdgeS004G019082P06LogDown - (1 : Rat)) / (q11EdgeS004G019082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G019082P06LogDown = N3.frac (-68511494215) (1031000133561) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G019082P06LogY = N3.frac (-68511494215) (1031000133561) := rfl
  have hInt23 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68511494215 : Int) * 1031000133561 = (-68511494215 : Int) * 1031000133561 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G019082P06LogDown = q11EdgeS004G019082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G019082P06LogH0 : Rat := ((34881661640009303602581015290959267480914405468504320672522021073695709204123788616104839879811614464185165675889007933684 : Rat) / 34830257555108063107476500185516191414943179193437105392930822991808519347336637386861662795755023073549455159601954101759)
def q11EdgeS004G019082P06LogH1 : Rat := ((10951428026855800210388005646133422361740209803989449054428698703930258263063947866781833821783173 : Rat) / 32767193275135486894213834009664369315397009415308466109613740909585445775647090796323956818248879)
def q11EdgeS004G019082P06LogH2 : Rat := ((30923894126343024660294865826317244194559988605445107240390292974762184224 : Rat) / 154131641638208535964946137622154307445070326146619885095623242492540587995)
def q11EdgeS004G019082P06LogH3 : Rat := ((4157198107555045401167952045931950055524465999517 : Rat) / 29000424607152636716343023145232509938601896795919)
def q11EdgeS004G019082P06LogH4 : Rat := ((434622905666183186301628 : Rat) / 3897524676476932741315977)
def q11EdgeS004G019082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082P06LogP1 : Rat := ((4693824839571978466225 : Rat) / 1062961275402799838540721)
def q11EdgeS004G019082P06LogP2 : Rat := ((22031991624582909385607214491375103465750625 : Rat) / 1129886673005946885052325577086980906698775199841)
def q11EdgeS004G019082P06LogP3 : Rat := ((103414309552709047866360350992944983548806594576265099305835140625 : Rat) / 1201025778999027552973606267185617980091457086856778325420440850591225361)
def q11EdgeS004G019082P06LogP4 : Rat := ((485408654945691466778838055007724379875932089915130056365428155994631880302394687890625 : Rat) / 1276643893836447541333006519857053349950532834362667510764171723750082302947289251804829486425281)
def q11EdgeS004G019082P06LogP5 : Rat := ((2278423201927310100745030247993935363118502153249793753065431619538865265205894599431519643008642268056640625 : Rat) / 1357023021627586874317266240994137327854929059484562547776525571109422831714414443643960888146299600268160590633842367601)
def q11EdgeS004G019082P06LogP6 : Rat := ((10694519420263529831782451679204356359804912439497175784300732258223475477509208416197017631682229131798598773424226991113525390625 : Rat) / 1442462921820220973105179412624997086284782401810570691318703289855379163355268093118125934866220477438306098011737249836073736990341127489580321)
theorem q11EdgeS004G019082P06LogH6_exact : hsum (q11EdgeS004G019082P06LogY ^ 2) 6 0 = q11EdgeS004G019082P06LogH6 := by
  have hBridge1 : q11EdgeS004G019082P06LogY = N3.frac (-68511494215) (1031000133561) := rfl
  have hInt2 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68511494215 : Int) * (-68511494215 : Int) * (1062961275402799838540721 : Int) = (4693824839571978466225 : Int) * 1031000133561 * 1031000133561 := rfl
  have hBridge6 : (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) = N3.frac (4693824839571978466225) (1062961275402799838540721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P06LogY ^ 2) = (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) := pow_two q11EdgeS004G019082P06LogY
  have hBridge8 : (q11EdgeS004G019082P06LogY ^ 2) = N3.frac (4693824839571978466225) (1062961275402799838540721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G019082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G019082P06LogH5_exact : hsum (q11EdgeS004G019082P06LogY ^ 2) 5 1 = q11EdgeS004G019082P06LogH5 := by
  have hBridge1 : q11EdgeS004G019082P06LogY = N3.frac (-68511494215) (1031000133561) := rfl
  have hInt2 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68511494215 : Int) * (-68511494215 : Int) * (1062961275402799838540721 : Int) = (4693824839571978466225 : Int) * 1031000133561 * 1031000133561 := rfl
  have hBridge6 : (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) = N3.frac (4693824839571978466225) (1062961275402799838540721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P06LogY ^ 2) = (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) := pow_two q11EdgeS004G019082P06LogY
  have hBridge8 : (q11EdgeS004G019082P06LogY ^ 2) = N3.frac (4693824839571978466225) (1062961275402799838540721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4693824839571978466225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1062961275402799838540721 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G019082P06LogY ^ 2) * q11EdgeS004G019082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082P06LogY ^ 2) * q11EdgeS004G019082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082P06LogY ^ 2) * q11EdgeS004G019082P06LogH6)) = q11EdgeS004G019082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P06LogY ^ 2) 5 0 q11EdgeS004G019082P06LogH6 q11EdgeS004G019082P06LogH5 q11EdgeS004G019082P06LogH6_exact hBridge32
theorem q11EdgeS004G019082P06LogH4_exact : hsum (q11EdgeS004G019082P06LogY ^ 2) 4 2 = q11EdgeS004G019082P06LogH4 := by
  have hBridge1 : q11EdgeS004G019082P06LogY = N3.frac (-68511494215) (1031000133561) := rfl
  have hInt2 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68511494215 : Int) * (-68511494215 : Int) * (1062961275402799838540721 : Int) = (4693824839571978466225 : Int) * 1031000133561 * 1031000133561 := rfl
  have hBridge6 : (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) = N3.frac (4693824839571978466225) (1062961275402799838540721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P06LogY ^ 2) = (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) := pow_two q11EdgeS004G019082P06LogY
  have hBridge8 : (q11EdgeS004G019082P06LogY ^ 2) = N3.frac (4693824839571978466225) (1062961275402799838540721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P06LogH4 = N3.frac (434622905666183186301628) (3897524676476932741315977) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11692574029430798223947931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4693824839571978466225 : Int) * (1 : Int) * (11692574029430798223947931 : Int) = (4693824839571978466225 : Int) * 1062961275402799838540721 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G019082P06LogY ^ 2) * q11EdgeS004G019082P06LogH5) = N3.frac (4693824839571978466225) (11692574029430798223947931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11692574029430798223947931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3897524676476932741315977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11692574029430798223947931 + (4693824839571978466225 : Int) * 9) * (3897524676476932741315977 : Int) = (434622905666183186301628 : Int) * 9 * 11692574029430798223947931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082P06LogY ^ 2) * q11EdgeS004G019082P06LogH5)) = N3.frac (434622905666183186301628) (3897524676476932741315977) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3897524676476932741315977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3897524676476932741315977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (434622905666183186301628 : Int) * 3897524676476932741315977 = (434622905666183186301628 : Int) * 3897524676476932741315977 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082P06LogY ^ 2) * q11EdgeS004G019082P06LogH5)) = q11EdgeS004G019082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P06LogY ^ 2) 4 1 q11EdgeS004G019082P06LogH5 q11EdgeS004G019082P06LogH4 q11EdgeS004G019082P06LogH5_exact hBridge32
theorem q11EdgeS004G019082P06LogH3_exact : hsum (q11EdgeS004G019082P06LogY ^ 2) 3 3 = q11EdgeS004G019082P06LogH3 := by
  have hBridge1 : q11EdgeS004G019082P06LogY = N3.frac (-68511494215) (1031000133561) := rfl
  have hInt2 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68511494215 : Int) * (-68511494215 : Int) * (1062961275402799838540721 : Int) = (4693824839571978466225 : Int) * 1031000133561 * 1031000133561 := rfl
  have hBridge6 : (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) = N3.frac (4693824839571978466225) (1062961275402799838540721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P06LogY ^ 2) = (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) := pow_two q11EdgeS004G019082P06LogY
  have hBridge8 : (q11EdgeS004G019082P06LogY ^ 2) = N3.frac (4693824839571978466225) (1062961275402799838540721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P06LogH3 = N3.frac (4157198107555045401167952045931950055524465999517) (29000424607152636716343023145232509938601896795919) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P06LogH4 = N3.frac (434622905666183186301628) (3897524676476932741315977) := rfl
  have hInt19 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3897524676476932741315977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4142917801021805245191860449318929991228842399417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4693824839571978466225 : Int) * (434622905666183186301628 : Int) * (4142917801021805245191860449318929991228842399417 : Int) = (2040043790462879425155942373288580613660514300 : Int) * 1062961275402799838540721 * 3897524676476932741315977 := rfl
  have hBridge23 : ((q11EdgeS004G019082P06LogY ^ 2) * q11EdgeS004G019082P06LogH4) = N3.frac (2040043790462879425155942373288580613660514300) (4142917801021805245191860449318929991228842399417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4142917801021805245191860449318929991228842399417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29000424607152636716343023145232509938601896795919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4142917801021805245191860449318929991228842399417 + (2040043790462879425155942373288580613660514300 : Int) * 7) * (29000424607152636716343023145232509938601896795919 : Int) = (4157198107555045401167952045931950055524465999517 : Int) * 7 * 4142917801021805245191860449318929991228842399417 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082P06LogY ^ 2) * q11EdgeS004G019082P06LogH4)) = N3.frac (4157198107555045401167952045931950055524465999517) (29000424607152636716343023145232509938601896795919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29000424607152636716343023145232509938601896795919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29000424607152636716343023145232509938601896795919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4157198107555045401167952045931950055524465999517 : Int) * 29000424607152636716343023145232509938601896795919 = (4157198107555045401167952045931950055524465999517 : Int) * 29000424607152636716343023145232509938601896795919 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082P06LogY ^ 2) * q11EdgeS004G019082P06LogH4)) = q11EdgeS004G019082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P06LogY ^ 2) 3 2 q11EdgeS004G019082P06LogH4 q11EdgeS004G019082P06LogH3 q11EdgeS004G019082P06LogH4_exact hBridge32
theorem q11EdgeS004G019082P06LogH2_exact : hsum (q11EdgeS004G019082P06LogY ^ 2) 2 4 = q11EdgeS004G019082P06LogH2 := by
  have hBridge1 : q11EdgeS004G019082P06LogY = N3.frac (-68511494215) (1031000133561) := rfl
  have hInt2 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68511494215 : Int) * (-68511494215 : Int) * (1062961275402799838540721 : Int) = (4693824839571978466225 : Int) * 1031000133561 * 1031000133561 := rfl
  have hBridge6 : (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) = N3.frac (4693824839571978466225) (1062961275402799838540721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P06LogY ^ 2) = (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) := pow_two q11EdgeS004G019082P06LogY
  have hBridge8 : (q11EdgeS004G019082P06LogY ^ 2) = N3.frac (4693824839571978466225) (1062961275402799838540721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P06LogH2 = N3.frac (30923894126343024660294865826317244194559988605445107240390292974762184224) (154131641638208535964946137622154307445070326146619885095623242492540587995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P06LogH3 = N3.frac (4157198107555045401167952045931950055524465999517) (29000424607152636716343023145232509938601896795919) := rfl
  have hInt19 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29000424607152636716343023145232509938601896795919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30826328327641707192989227524430861489014065229323977019124648498508117599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4693824839571978466225 : Int) * (4157198107555045401167952045931950055524465999517 : Int) * (30826328327641707192989227524430861489014065229323977019124648498508117599 : Int) = (19513159740263493461127660377276541109184675224226044253128895250813325 : Int) * 1062961275402799838540721 * 29000424607152636716343023145232509938601896795919 := rfl
  have hBridge23 : ((q11EdgeS004G019082P06LogY ^ 2) * q11EdgeS004G019082P06LogH3) = N3.frac (19513159740263493461127660377276541109184675224226044253128895250813325) (30826328327641707192989227524430861489014065229323977019124648498508117599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30826328327641707192989227524430861489014065229323977019124648498508117599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (154131641638208535964946137622154307445070326146619885095623242492540587995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30826328327641707192989227524430861489014065229323977019124648498508117599 + (19513159740263493461127660377276541109184675224226044253128895250813325 : Int) * 5) * (154131641638208535964946137622154307445070326146619885095623242492540587995 : Int) = (30923894126343024660294865826317244194559988605445107240390292974762184224 : Int) * 5 * 30826328327641707192989227524430861489014065229323977019124648498508117599 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082P06LogY ^ 2) * q11EdgeS004G019082P06LogH3)) = N3.frac (30923894126343024660294865826317244194559988605445107240390292974762184224) (154131641638208535964946137622154307445070326146619885095623242492540587995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (154131641638208535964946137622154307445070326146619885095623242492540587995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154131641638208535964946137622154307445070326146619885095623242492540587995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30923894126343024660294865826317244194559988605445107240390292974762184224 : Int) * 154131641638208535964946137622154307445070326146619885095623242492540587995 = (30923894126343024660294865826317244194559988605445107240390292974762184224 : Int) * 154131641638208535964946137622154307445070326146619885095623242492540587995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082P06LogY ^ 2) * q11EdgeS004G019082P06LogH3)) = q11EdgeS004G019082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P06LogY ^ 2) 2 3 q11EdgeS004G019082P06LogH3 q11EdgeS004G019082P06LogH2 q11EdgeS004G019082P06LogH3_exact hBridge32
theorem q11EdgeS004G019082P06LogH1_exact : hsum (q11EdgeS004G019082P06LogY ^ 2) 1 5 = q11EdgeS004G019082P06LogH1 := by
  have hBridge1 : q11EdgeS004G019082P06LogY = N3.frac (-68511494215) (1031000133561) := rfl
  have hInt2 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68511494215 : Int) * (-68511494215 : Int) * (1062961275402799838540721 : Int) = (4693824839571978466225 : Int) * 1031000133561 * 1031000133561 := rfl
  have hBridge6 : (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) = N3.frac (4693824839571978466225) (1062961275402799838540721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P06LogY ^ 2) = (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) := pow_two q11EdgeS004G019082P06LogY
  have hBridge8 : (q11EdgeS004G019082P06LogY ^ 2) = N3.frac (4693824839571978466225) (1062961275402799838540721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P06LogH1 = N3.frac (10951428026855800210388005646133422361740209803989449054428698703930258263063947866781833821783173) (32767193275135486894213834009664369315397009415308466109613740909585445775647090796323956818248879) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P06LogH2 = N3.frac (30923894126343024660294865826317244194559988605445107240390292974762184224) (154131641638208535964946137622154307445070326146619885095623242492540587995) := rfl
  have hInt19 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (154131641638208535964946137622154307445070326146619885095623242492540587995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32767193275135486894213834009664369315397009415308466109613740909585445775647090796323956818248879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4693824839571978466225 : Int) * (30923894126343024660294865826317244194559988605445107240390292974762184224 : Int) * (32767193275135486894213834009664369315397009415308466109613740909585445775647090796323956818248879 : Int) = (29030268477304578983394309578632589941206665553293684557451734068443004514917601340514882366880 : Int) * 1062961275402799838540721 * 154131641638208535964946137622154307445070326146619885095623242492540587995 := rfl
  have hBridge23 : ((q11EdgeS004G019082P06LogY ^ 2) * q11EdgeS004G019082P06LogH2) = N3.frac (29030268477304578983394309578632589941206665553293684557451734068443004514917601340514882366880) (32767193275135486894213834009664369315397009415308466109613740909585445775647090796323956818248879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32767193275135486894213834009664369315397009415308466109613740909585445775647090796323956818248879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32767193275135486894213834009664369315397009415308466109613740909585445775647090796323956818248879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32767193275135486894213834009664369315397009415308466109613740909585445775647090796323956818248879 + (29030268477304578983394309578632589941206665553293684557451734068443004514917601340514882366880 : Int) * 3) * (32767193275135486894213834009664369315397009415308466109613740909585445775647090796323956818248879 : Int) = (10951428026855800210388005646133422361740209803989449054428698703930258263063947866781833821783173 : Int) * 3 * 32767193275135486894213834009664369315397009415308466109613740909585445775647090796323956818248879 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082P06LogY ^ 2) * q11EdgeS004G019082P06LogH2)) = N3.frac (10951428026855800210388005646133422361740209803989449054428698703930258263063947866781833821783173) (32767193275135486894213834009664369315397009415308466109613740909585445775647090796323956818248879) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32767193275135486894213834009664369315397009415308466109613740909585445775647090796323956818248879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32767193275135486894213834009664369315397009415308466109613740909585445775647090796323956818248879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10951428026855800210388005646133422361740209803989449054428698703930258263063947866781833821783173 : Int) * 32767193275135486894213834009664369315397009415308466109613740909585445775647090796323956818248879 = (10951428026855800210388005646133422361740209803989449054428698703930258263063947866781833821783173 : Int) * 32767193275135486894213834009664369315397009415308466109613740909585445775647090796323956818248879 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082P06LogY ^ 2) * q11EdgeS004G019082P06LogH2)) = q11EdgeS004G019082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P06LogY ^ 2) 1 4 q11EdgeS004G019082P06LogH2 q11EdgeS004G019082P06LogH1 q11EdgeS004G019082P06LogH2_exact hBridge32
theorem q11EdgeS004G019082P06LogH0_exact : hsum (q11EdgeS004G019082P06LogY ^ 2) 0 6 = q11EdgeS004G019082P06LogH0 := by
  have hBridge1 : q11EdgeS004G019082P06LogY = N3.frac (-68511494215) (1031000133561) := rfl
  have hInt2 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68511494215 : Int) * (-68511494215 : Int) * (1062961275402799838540721 : Int) = (4693824839571978466225 : Int) * 1031000133561 * 1031000133561 := rfl
  have hBridge6 : (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) = N3.frac (4693824839571978466225) (1062961275402799838540721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P06LogY ^ 2) = (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) := pow_two q11EdgeS004G019082P06LogY
  have hBridge8 : (q11EdgeS004G019082P06LogY ^ 2) = N3.frac (4693824839571978466225) (1062961275402799838540721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P06LogH0 = N3.frac (34881661640009303602581015290959267480914405468504320672522021073695709204123788616104839879811614464185165675889007933684) (34830257555108063107476500185516191414943179193437105392930822991808519347336637386861662795755023073549455159601954101759) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P06LogH1 = N3.frac (10951428026855800210388005646133422361740209803989449054428698703930258263063947866781833821783173) (32767193275135486894213834009664369315397009415308466109613740909585445775647090796323956818248879) := rfl
  have hInt19 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32767193275135486894213834009664369315397009415308466109613740909585445775647090796323956818248879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34830257555108063107476500185516191414943179193437105392930822991808519347336637386861662795755023073549455159601954101759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4693824839571978466225 : Int) * (10951428026855800210388005646133422361740209803989449054428698703930258263063947866781833821783173 : Int) * (34830257555108063107476500185516191414943179193437105392930822991808519347336637386861662795755023073549455159601954101759 : Int) = (51404084901240495104515105443076065971226275067215279591198081887189856787151229243177084056591390635710516287053831925 : Int) * 1062961275402799838540721 * 32767193275135486894213834009664369315397009415308466109613740909585445775647090796323956818248879 := rfl
  have hBridge23 : ((q11EdgeS004G019082P06LogY ^ 2) * q11EdgeS004G019082P06LogH1) = N3.frac (51404084901240495104515105443076065971226275067215279591198081887189856787151229243177084056591390635710516287053831925) (34830257555108063107476500185516191414943179193437105392930822991808519347336637386861662795755023073549455159601954101759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34830257555108063107476500185516191414943179193437105392930822991808519347336637386861662795755023073549455159601954101759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34830257555108063107476500185516191414943179193437105392930822991808519347336637386861662795755023073549455159601954101759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34830257555108063107476500185516191414943179193437105392930822991808519347336637386861662795755023073549455159601954101759 + (51404084901240495104515105443076065971226275067215279591198081887189856787151229243177084056591390635710516287053831925 : Int) * 1) * (34830257555108063107476500185516191414943179193437105392930822991808519347336637386861662795755023073549455159601954101759 : Int) = (34881661640009303602581015290959267480914405468504320672522021073695709204123788616104839879811614464185165675889007933684 : Int) * 1 * 34830257555108063107476500185516191414943179193437105392930822991808519347336637386861662795755023073549455159601954101759 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082P06LogY ^ 2) * q11EdgeS004G019082P06LogH1)) = N3.frac (34881661640009303602581015290959267480914405468504320672522021073695709204123788616104839879811614464185165675889007933684) (34830257555108063107476500185516191414943179193437105392930822991808519347336637386861662795755023073549455159601954101759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34830257555108063107476500185516191414943179193437105392930822991808519347336637386861662795755023073549455159601954101759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34830257555108063107476500185516191414943179193437105392930822991808519347336637386861662795755023073549455159601954101759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34881661640009303602581015290959267480914405468504320672522021073695709204123788616104839879811614464185165675889007933684 : Int) * 34830257555108063107476500185516191414943179193437105392930822991808519347336637386861662795755023073549455159601954101759 = (34881661640009303602581015290959267480914405468504320672522021073695709204123788616104839879811614464185165675889007933684 : Int) * 34830257555108063107476500185516191414943179193437105392930822991808519347336637386861662795755023073549455159601954101759 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082P06LogY ^ 2) * q11EdgeS004G019082P06LogH1)) = q11EdgeS004G019082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P06LogY ^ 2) 0 5 q11EdgeS004G019082P06LogH1 q11EdgeS004G019082P06LogH0 q11EdgeS004G019082P06LogH1_exact hBridge32
theorem q11EdgeS004G019082P06LogP0_exact : (q11EdgeS004G019082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G019082P06LogP0 := by
  have hBridge1 : q11EdgeS004G019082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G019082P06LogP1_exact : (q11EdgeS004G019082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G019082P06LogP1 := by
  have hBridge1 : q11EdgeS004G019082P06LogP1 = N3.frac (4693824839571978466225) (1062961275402799838540721) := rfl
  have hBridge2 : q11EdgeS004G019082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082P06LogY = N3.frac (-68511494215) (1031000133561) := rfl
  have hInt4 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68511494215 : Int) * (-68511494215 : Int) * (1062961275402799838540721 : Int) = (4693824839571978466225 : Int) * 1031000133561 * 1031000133561 := rfl
  have hBridge8 : (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) = N3.frac (4693824839571978466225) (1062961275402799838540721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P06LogY ^ 2) = (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) := pow_two q11EdgeS004G019082P06LogY
  have hBridge10 : (q11EdgeS004G019082P06LogY ^ 2) = N3.frac (4693824839571978466225) (1062961275402799838540721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4693824839571978466225 : Int) * (1062961275402799838540721 : Int) = (4693824839571978466225 : Int) * 1 * 1062961275402799838540721 := rfl
  have hBridge15 : (q11EdgeS004G019082P06LogP0 * (q11EdgeS004G019082P06LogY ^ 2)) = N3.frac (4693824839571978466225) (1062961275402799838540721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4693824839571978466225 : Int) * 1062961275402799838540721 = (4693824839571978466225 : Int) * 1062961275402799838540721 := rfl
  have hBridge19 : (q11EdgeS004G019082P06LogP0 * (q11EdgeS004G019082P06LogY ^ 2)) = q11EdgeS004G019082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P06LogY ^ 2) 0 q11EdgeS004G019082P06LogP0 q11EdgeS004G019082P06LogP1 q11EdgeS004G019082P06LogP0_exact hBridge19
theorem q11EdgeS004G019082P06LogP2_exact : (q11EdgeS004G019082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G019082P06LogP2 := by
  have hBridge1 : q11EdgeS004G019082P06LogP2 = N3.frac (22031991624582909385607214491375103465750625) (1129886673005946885052325577086980906698775199841) := rfl
  have hBridge2 : q11EdgeS004G019082P06LogP1 = N3.frac (4693824839571978466225) (1062961275402799838540721) := rfl
  have hBridge3 : q11EdgeS004G019082P06LogY = N3.frac (-68511494215) (1031000133561) := rfl
  have hInt4 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68511494215 : Int) * (-68511494215 : Int) * (1062961275402799838540721 : Int) = (4693824839571978466225 : Int) * 1031000133561 * 1031000133561 := rfl
  have hBridge8 : (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) = N3.frac (4693824839571978466225) (1062961275402799838540721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P06LogY ^ 2) = (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) := pow_two q11EdgeS004G019082P06LogY
  have hBridge10 : (q11EdgeS004G019082P06LogY ^ 2) = N3.frac (4693824839571978466225) (1062961275402799838540721) := hBridge9.trans hBridge8
  have hInt11 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1129886673005946885052325577086980906698775199841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4693824839571978466225 : Int) * (4693824839571978466225 : Int) * (1129886673005946885052325577086980906698775199841 : Int) = (22031991624582909385607214491375103465750625 : Int) * 1062961275402799838540721 * 1062961275402799838540721 := rfl
  have hBridge15 : (q11EdgeS004G019082P06LogP1 * (q11EdgeS004G019082P06LogY ^ 2)) = N3.frac (22031991624582909385607214491375103465750625) (1129886673005946885052325577086980906698775199841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1129886673005946885052325577086980906698775199841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1129886673005946885052325577086980906698775199841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22031991624582909385607214491375103465750625 : Int) * 1129886673005946885052325577086980906698775199841 = (22031991624582909385607214491375103465750625 : Int) * 1129886673005946885052325577086980906698775199841 := rfl
  have hBridge19 : (q11EdgeS004G019082P06LogP1 * (q11EdgeS004G019082P06LogY ^ 2)) = q11EdgeS004G019082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P06LogY ^ 2) 1 q11EdgeS004G019082P06LogP1 q11EdgeS004G019082P06LogP2 q11EdgeS004G019082P06LogP1_exact hBridge19
theorem q11EdgeS004G019082P06LogP3_exact : (q11EdgeS004G019082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G019082P06LogP3 := by
  have hBridge1 : q11EdgeS004G019082P06LogP3 = N3.frac (103414309552709047866360350992944983548806594576265099305835140625) (1201025778999027552973606267185617980091457086856778325420440850591225361) := rfl
  have hBridge2 : q11EdgeS004G019082P06LogP2 = N3.frac (22031991624582909385607214491375103465750625) (1129886673005946885052325577086980906698775199841) := rfl
  have hBridge3 : q11EdgeS004G019082P06LogY = N3.frac (-68511494215) (1031000133561) := rfl
  have hInt4 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68511494215 : Int) * (-68511494215 : Int) * (1062961275402799838540721 : Int) = (4693824839571978466225 : Int) * 1031000133561 * 1031000133561 := rfl
  have hBridge8 : (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) = N3.frac (4693824839571978466225) (1062961275402799838540721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P06LogY ^ 2) = (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) := pow_two q11EdgeS004G019082P06LogY
  have hBridge10 : (q11EdgeS004G019082P06LogY ^ 2) = N3.frac (4693824839571978466225) (1062961275402799838540721) := hBridge9.trans hBridge8
  have hInt11 : (1129886673005946885052325577086980906698775199841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1201025778999027552973606267185617980091457086856778325420440850591225361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22031991624582909385607214491375103465750625 : Int) * (4693824839571978466225 : Int) * (1201025778999027552973606267185617980091457086856778325420440850591225361 : Int) = (103414309552709047866360350992944983548806594576265099305835140625 : Int) * 1129886673005946885052325577086980906698775199841 * 1062961275402799838540721 := rfl
  have hBridge15 : (q11EdgeS004G019082P06LogP2 * (q11EdgeS004G019082P06LogY ^ 2)) = N3.frac (103414309552709047866360350992944983548806594576265099305835140625) (1201025778999027552973606267185617980091457086856778325420440850591225361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1201025778999027552973606267185617980091457086856778325420440850591225361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1201025778999027552973606267185617980091457086856778325420440850591225361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103414309552709047866360350992944983548806594576265099305835140625 : Int) * 1201025778999027552973606267185617980091457086856778325420440850591225361 = (103414309552709047866360350992944983548806594576265099305835140625 : Int) * 1201025778999027552973606267185617980091457086856778325420440850591225361 := rfl
  have hBridge19 : (q11EdgeS004G019082P06LogP2 * (q11EdgeS004G019082P06LogY ^ 2)) = q11EdgeS004G019082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P06LogY ^ 2) 2 q11EdgeS004G019082P06LogP2 q11EdgeS004G019082P06LogP3 q11EdgeS004G019082P06LogP2_exact hBridge19
theorem q11EdgeS004G019082P06LogP4_exact : (q11EdgeS004G019082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G019082P06LogP4 := by
  have hBridge1 : q11EdgeS004G019082P06LogP4 = N3.frac (485408654945691466778838055007724379875932089915130056365428155994631880302394687890625) (1276643893836447541333006519857053349950532834362667510764171723750082302947289251804829486425281) := rfl
  have hBridge2 : q11EdgeS004G019082P06LogP3 = N3.frac (103414309552709047866360350992944983548806594576265099305835140625) (1201025778999027552973606267185617980091457086856778325420440850591225361) := rfl
  have hBridge3 : q11EdgeS004G019082P06LogY = N3.frac (-68511494215) (1031000133561) := rfl
  have hInt4 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68511494215 : Int) * (-68511494215 : Int) * (1062961275402799838540721 : Int) = (4693824839571978466225 : Int) * 1031000133561 * 1031000133561 := rfl
  have hBridge8 : (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) = N3.frac (4693824839571978466225) (1062961275402799838540721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P06LogY ^ 2) = (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) := pow_two q11EdgeS004G019082P06LogY
  have hBridge10 : (q11EdgeS004G019082P06LogY ^ 2) = N3.frac (4693824839571978466225) (1062961275402799838540721) := hBridge9.trans hBridge8
  have hInt11 : (1201025778999027552973606267185617980091457086856778325420440850591225361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1276643893836447541333006519857053349950532834362667510764171723750082302947289251804829486425281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103414309552709047866360350992944983548806594576265099305835140625 : Int) * (4693824839571978466225 : Int) * (1276643893836447541333006519857053349950532834362667510764171723750082302947289251804829486425281 : Int) = (485408654945691466778838055007724379875932089915130056365428155994631880302394687890625 : Int) * 1201025778999027552973606267185617980091457086856778325420440850591225361 * 1062961275402799838540721 := rfl
  have hBridge15 : (q11EdgeS004G019082P06LogP3 * (q11EdgeS004G019082P06LogY ^ 2)) = N3.frac (485408654945691466778838055007724379875932089915130056365428155994631880302394687890625) (1276643893836447541333006519857053349950532834362667510764171723750082302947289251804829486425281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1276643893836447541333006519857053349950532834362667510764171723750082302947289251804829486425281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1276643893836447541333006519857053349950532834362667510764171723750082302947289251804829486425281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (485408654945691466778838055007724379875932089915130056365428155994631880302394687890625 : Int) * 1276643893836447541333006519857053349950532834362667510764171723750082302947289251804829486425281 = (485408654945691466778838055007724379875932089915130056365428155994631880302394687890625 : Int) * 1276643893836447541333006519857053349950532834362667510764171723750082302947289251804829486425281 := rfl
  have hBridge19 : (q11EdgeS004G019082P06LogP3 * (q11EdgeS004G019082P06LogY ^ 2)) = q11EdgeS004G019082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P06LogY ^ 2) 3 q11EdgeS004G019082P06LogP3 q11EdgeS004G019082P06LogP4 q11EdgeS004G019082P06LogP3_exact hBridge19
theorem q11EdgeS004G019082P06LogP5_exact : (q11EdgeS004G019082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G019082P06LogP5 := by
  have hBridge1 : q11EdgeS004G019082P06LogP5 = N3.frac (2278423201927310100745030247993935363118502153249793753065431619538865265205894599431519643008642268056640625) (1357023021627586874317266240994137327854929059484562547776525571109422831714414443643960888146299600268160590633842367601) := rfl
  have hBridge2 : q11EdgeS004G019082P06LogP4 = N3.frac (485408654945691466778838055007724379875932089915130056365428155994631880302394687890625) (1276643893836447541333006519857053349950532834362667510764171723750082302947289251804829486425281) := rfl
  have hBridge3 : q11EdgeS004G019082P06LogY = N3.frac (-68511494215) (1031000133561) := rfl
  have hInt4 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68511494215 : Int) * (-68511494215 : Int) * (1062961275402799838540721 : Int) = (4693824839571978466225 : Int) * 1031000133561 * 1031000133561 := rfl
  have hBridge8 : (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) = N3.frac (4693824839571978466225) (1062961275402799838540721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P06LogY ^ 2) = (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) := pow_two q11EdgeS004G019082P06LogY
  have hBridge10 : (q11EdgeS004G019082P06LogY ^ 2) = N3.frac (4693824839571978466225) (1062961275402799838540721) := hBridge9.trans hBridge8
  have hInt11 : (1276643893836447541333006519857053349950532834362667510764171723750082302947289251804829486425281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1357023021627586874317266240994137327854929059484562547776525571109422831714414443643960888146299600268160590633842367601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (485408654945691466778838055007724379875932089915130056365428155994631880302394687890625 : Int) * (4693824839571978466225 : Int) * (1357023021627586874317266240994137327854929059484562547776525571109422831714414443643960888146299600268160590633842367601 : Int) = (2278423201927310100745030247993935363118502153249793753065431619538865265205894599431519643008642268056640625 : Int) * 1276643893836447541333006519857053349950532834362667510764171723750082302947289251804829486425281 * 1062961275402799838540721 := rfl
  have hBridge15 : (q11EdgeS004G019082P06LogP4 * (q11EdgeS004G019082P06LogY ^ 2)) = N3.frac (2278423201927310100745030247993935363118502153249793753065431619538865265205894599431519643008642268056640625) (1357023021627586874317266240994137327854929059484562547776525571109422831714414443643960888146299600268160590633842367601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1357023021627586874317266240994137327854929059484562547776525571109422831714414443643960888146299600268160590633842367601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1357023021627586874317266240994137327854929059484562547776525571109422831714414443643960888146299600268160590633842367601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2278423201927310100745030247993935363118502153249793753065431619538865265205894599431519643008642268056640625 : Int) * 1357023021627586874317266240994137327854929059484562547776525571109422831714414443643960888146299600268160590633842367601 = (2278423201927310100745030247993935363118502153249793753065431619538865265205894599431519643008642268056640625 : Int) * 1357023021627586874317266240994137327854929059484562547776525571109422831714414443643960888146299600268160590633842367601 := rfl
  have hBridge19 : (q11EdgeS004G019082P06LogP4 * (q11EdgeS004G019082P06LogY ^ 2)) = q11EdgeS004G019082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P06LogY ^ 2) 4 q11EdgeS004G019082P06LogP4 q11EdgeS004G019082P06LogP5 q11EdgeS004G019082P06LogP4_exact hBridge19
theorem q11EdgeS004G019082P06LogP6_exact : (q11EdgeS004G019082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G019082P06LogP6 := by
  have hBridge1 : q11EdgeS004G019082P06LogP6 = N3.frac (10694519420263529831782451679204356359804912439497175784300732258223475477509208416197017631682229131798598773424226991113525390625) (1442462921820220973105179412624997086284782401810570691318703289855379163355268093118125934866220477438306098011737249836073736990341127489580321) := rfl
  have hBridge2 : q11EdgeS004G019082P06LogP5 = N3.frac (2278423201927310100745030247993935363118502153249793753065431619538865265205894599431519643008642268056640625) (1357023021627586874317266240994137327854929059484562547776525571109422831714414443643960888146299600268160590633842367601) := rfl
  have hBridge3 : q11EdgeS004G019082P06LogY = N3.frac (-68511494215) (1031000133561) := rfl
  have hInt4 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68511494215 : Int) * (-68511494215 : Int) * (1062961275402799838540721 : Int) = (4693824839571978466225 : Int) * 1031000133561 * 1031000133561 := rfl
  have hBridge8 : (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) = N3.frac (4693824839571978466225) (1062961275402799838540721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P06LogY ^ 2) = (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) := pow_two q11EdgeS004G019082P06LogY
  have hBridge10 : (q11EdgeS004G019082P06LogY ^ 2) = N3.frac (4693824839571978466225) (1062961275402799838540721) := hBridge9.trans hBridge8
  have hInt11 : (1357023021627586874317266240994137327854929059484562547776525571109422831714414443643960888146299600268160590633842367601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1442462921820220973105179412624997086284782401810570691318703289855379163355268093118125934866220477438306098011737249836073736990341127489580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2278423201927310100745030247993935363118502153249793753065431619538865265205894599431519643008642268056640625 : Int) * (4693824839571978466225 : Int) * (1442462921820220973105179412624997086284782401810570691318703289855379163355268093118125934866220477438306098011737249836073736990341127489580321 : Int) = (10694519420263529831782451679204356359804912439497175784300732258223475477509208416197017631682229131798598773424226991113525390625 : Int) * 1357023021627586874317266240994137327854929059484562547776525571109422831714414443643960888146299600268160590633842367601 * 1062961275402799838540721 := rfl
  have hBridge15 : (q11EdgeS004G019082P06LogP5 * (q11EdgeS004G019082P06LogY ^ 2)) = N3.frac (10694519420263529831782451679204356359804912439497175784300732258223475477509208416197017631682229131798598773424226991113525390625) (1442462921820220973105179412624997086284782401810570691318703289855379163355268093118125934866220477438306098011737249836073736990341127489580321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1442462921820220973105179412624997086284782401810570691318703289855379163355268093118125934866220477438306098011737249836073736990341127489580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1442462921820220973105179412624997086284782401810570691318703289855379163355268093118125934866220477438306098011737249836073736990341127489580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10694519420263529831782451679204356359804912439497175784300732258223475477509208416197017631682229131798598773424226991113525390625 : Int) * 1442462921820220973105179412624997086284782401810570691318703289855379163355268093118125934866220477438306098011737249836073736990341127489580321 = (10694519420263529831782451679204356359804912439497175784300732258223475477509208416197017631682229131798598773424226991113525390625 : Int) * 1442462921820220973105179412624997086284782401810570691318703289855379163355268093118125934866220477438306098011737249836073736990341127489580321 := rfl
  have hBridge19 : (q11EdgeS004G019082P06LogP5 * (q11EdgeS004G019082P06LogY ^ 2)) = q11EdgeS004G019082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P06LogY ^ 2) 5 q11EdgeS004G019082P06LogP5 q11EdgeS004G019082P06LogP6 q11EdgeS004G019082P06LogP5_exact hBridge19
def q11EdgeS004G019082P06LogPositive : QI := ⟨((76972418975 : Rat) / 137438953472), ((307889675901 : Rat) / 549755813888)⟩
theorem q11EdgeS004G019082P06LogPositive_exact : logPos q11EdgeS004G019082P06LogArgument q11EdgeS004G019082P06LogK = q11EdgeS004G019082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G019082P06LogArgument q11EdgeS004G019082P06LogK q11EdgeS004G019082P06LogDown q11EdgeS004G019082P06LogUp q11EdgeS004G019082P06LogY q11EdgeS004G019082P06LogH0 q11EdgeS004G019082P06LogP6 q11EdgeS004G019082P06LogPositive
    q11EdgeS004G019082P06LogDown_exact q11EdgeS004G019082P06LogUp_exact q11EdgeS004G019082P06LogY_exact q11EdgeS004G019082P06LogH0_exact q11EdgeS004G019082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P06LogDown = N3.frac (481244319673) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G019082P06LogUp = N3.frac (962488639347) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G019082P06LogY = N3.frac (-68511494215) (1031000133561) := rfl
  have hBridge7 : q11EdgeS004G019082P06LogH0 = N3.frac (34881661640009303602581015290959267480914405468504320672522021073695709204123788616104839879811614464185165675889007933684) (34830257555108063107476500185516191414943179193437105392930822991808519347336637386861662795755023073549455159601954101759) := rfl
  have hBridge8 : q11EdgeS004G019082P06LogP6 = N3.frac (10694519420263529831782451679204356359804912439497175784300732258223475477509208416197017631682229131798598773424226991113525390625) (1442462921820220973105179412624997086284782401810570691318703289855379163355268093118125934866220477438306098011737249836073736990341127489580321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (481244319673 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481244319672 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G019082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1031000133561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1031000133560 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68511494215 : Int) * 1 < (0 : Int) * 1031000133561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68511494214 rfl
  have hBridge16 : q11EdgeS004G019082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G019082P06LogY) = N3.frac (68511494215) (1031000133561) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68511494215) (1031000133561))
  have hInt18 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34830257555108063107476500185516191414943179193437105392930822991808519347336637386861662795755023073549455159601954101759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35910000191280442381596288388936034626534459319659611914764911889788233056041725695483000369053973452666124995888395250510120785033799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68511494215 : Int) * (34881661640009303602581015290959267480914405468504320672522021073695709204123788616104839879811614464185165675889007933684 : Int) * (35910000191280442381596288388936034626534459319659611914764911889788233056041725695483000369053973452666124995888395250510120785033799 : Int) = (-2389794759659084816314407888175382395819304913165598130457997356250611669808649197916149593259214719652832302892486332030680469638060 : Int) * 1031000133561 * 34830257555108063107476500185516191414943179193437105392930822991808519347336637386861662795755023073549455159601954101759 := rfl
  have hBridge22 : (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogH0) = N3.frac (-2389794759659084816314407888175382395819304913165598130457997356250611669808649197916149593259214719652832302892486332030680469638060) (35910000191280442381596288388936034626534459319659611914764911889788233056041725695483000369053973452666124995888395250510120785033799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35910000191280442381596288388936034626534459319659611914764911889788233056041725695483000369053973452666124995888395250510120785033799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35910000191280442381596288388936034626534459319659611914764911889788233056041725695483000369053973452666124995888395250510120785033799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2389794759659084816314407888175382395819304913165598130457997356250611669808649197916149593259214719652832302892486332030680469638060 : Int) * (35910000191280442381596288388936034626534459319659611914764911889788233056041725695483000369053973452666124995888395250510120785033799 : Int) = (-4779589519318169632628815776350764791638609826331196260915994712501223339617298395832299186518429439305664605784972664061360939276120 : Int) * 1 * 35910000191280442381596288388936034626534459319659611914764911889788233056041725695483000369053973452666124995888395250510120785033799 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogH0)) = N3.frac (-4779589519318169632628815776350764791638609826331196260915994712501223339617298395832299186518429439305664605784972664061360939276120) (35910000191280442381596288388936034626534459319659611914764911889788233056041725695483000369053973452666124995888395250510120785033799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1442462921820220973105179412624997086284782401810570691318703289855379163355268093118125934866220477438306098011737249836073736990341127489580321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1487179465053438124501973363317239525566846497548520750971215195058226013793577840897749623797091298906166774187701861126630848192886088608708639586837253081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68511494215 : Int) * (10694519420263529831782451679204356359804912439497175784300732258223475477509208416197017631682229131798598773424226991113525390625 : Int) * (1487179465053438124501973363317239525566846497548520750971215195058226013793577840897749623797091298906166774187701861126630848192886088608708639586837253081 : Int) = (732697505393589977845643361358326296547572717127192296254957705929541526354566495015511285773250041881524172410560023242521151208060302734375 : Int) * 1031000133561 * 1442462921820220973105179412624997086284782401810570691318703289855379163355268093118125934866220477438306098011737249836073736990341127489580321 := rfl
  have hBridge32 : ((-q11EdgeS004G019082P06LogY) * q11EdgeS004G019082P06LogP6) = N3.frac (732697505393589977845643361358326296547572717127192296254957705929541526354566495015511285773250041881524172410560023242521151208060302734375) (1487179465053438124501973363317239525566846497548520750971215195058226013793577840897749623797091298906166774187701861126630848192886088608708639586837253081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1031000133561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68511494215 : Int) * (-68511494215 : Int) * (1062961275402799838540721 : Int) = (4693824839571978466225 : Int) * 1031000133561 * 1031000133561 := rfl
  have hBridge37 : (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) = N3.frac (4693824839571978466225) (1062961275402799838540721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G019082P06LogY ^ 2) = (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogY) := pow_two q11EdgeS004G019082P06LogY
  have hBridge39 : (q11EdgeS004G019082P06LogY ^ 2) = N3.frac (4693824839571978466225) (1062961275402799838540721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1062961275402799838540721 - (4693824839571978466225 : Int) * 1) * (1062961275402799838540721 : Int) = (1058267450563227860074496 : Int) * 1 * 1062961275402799838540721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G019082P06LogY ^ 2)) = N3.frac (1058267450563227860074496) (1062961275402799838540721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1487179465053438124501973363317239525566846497548520750971215195058226013793577840897749623797091298906166774187701861126630848192886088608708639586837253081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1062961275402799838540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1480612377356547216508576232708312505437805668600882880913057047418510932942829612162425068681477678952189237214872865270363715292560951774830854406831865856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1058267450563227860074496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (732697505393589977845643361358326296547572717127192296254957705929541526354566495015511285773250041881524172410560023242521151208060302734375 : Int) * 1062961275402799838540721 * (1480612377356547216508576232708312505437805668600882880913057047418510932942829612162425068681477678952189237214872865270363715292560951774830854406831865856 : Int) = (732697505393589977845643361358326296547572717127192296254957705929541526354566495015511285773250041881524172410560023242521151208060302734375 : Int) * 1487179465053438124501973363317239525566846497548520750971215195058226013793577840897749623797091298906166774187701861126630848192886088608708639586837253081 * (1058267450563227860074496 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G019082P06LogY) * q11EdgeS004G019082P06LogP6) / ((1 : Rat) - (q11EdgeS004G019082P06LogY ^ 2))) = N3.frac (732697505393589977845643361358326296547572717127192296254957705929541526354566495015511285773250041881524172410560023242521151208060302734375) (1480612377356547216508576232708312505437805668600882880913057047418510932942829612162425068681477678952189237214872865270363715292560951774830854406831865856) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1480612377356547216508576232708312505437805668600882880913057047418510932942829612162425068681477678952189237214872865270363715292560951774830854406831865856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (740306188678273608254288116354156252718902834300441440456528523709255466471414806081212534340738839476094618607436432635181857646280475887415427203415932928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (732697505393589977845643361358326296547572717127192296254957705929541526354566495015511285773250041881524172410560023242521151208060302734375 : Int) * (740306188678273608254288116354156252718902834300441440456528523709255466471414806081212534340738839476094618607436432635181857646280475887415427203415932928 : Int) = (732697505393589977845643361358326296547572717127192296254957705929541526354566495015511285773250041881524172410560023242521151208060302734375 : Int) * 1 * 1480612377356547216508576232708312505437805668600882880913057047418510932942829612162425068681477678952189237214872865270363715292560951774830854406831865856 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G019082P06LogY) * q11EdgeS004G019082P06LogP6) / ((1 : Rat) - (q11EdgeS004G019082P06LogY ^ 2)))) = N3.frac (732697505393589977845643361358326296547572717127192296254957705929541526354566495015511285773250041881524172410560023242521151208060302734375) (740306188678273608254288116354156252718902834300441440456528523709255466471414806081212534340738839476094618607436432635181857646280475887415427203415932928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G019082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G019082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G019082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G019082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((962488639347 : Int) * 549755813888 - (481244319673 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G019082P06LogUp - q11EdgeS004G019082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (962488639346 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (481244319673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (962488639346 : Int) = (1 : Int) * 1099511627776 * (481244319673 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G019082P06LogUp - q11EdgeS004G019082P06LogDown) / q11EdgeS004G019082P06LogDown) = N3.frac (1) (962488639346) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (35910000191280442381596288388936034626534459319659611914764911889788233056041725695483000369053973452666124995888395250510120785033799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (740306188678273608254288116354156252718902834300441440456528523709255466471414806081212534340738839476094618607436432635181857646280475887415427203415932928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (57003576528227067835580184959270031459355518241133990915152696325612670918298940068253365144236890639659285632772605312909003038763596643330987894663026835456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4779589519318169632628815776350764791638609826331196260915994712501223339617298395832299186518429439305664605784972664061360939276120 : Int) * 740306188678273608254288116354156252718902834300441440456528523709255466471414806081212534340738839476094618607436432635181857646280475887415427203415932928 - (732697505393589977845643361358326296547572717127192296254957705929541526354566495015511285773250041881524172410560023242521151208060302734375 : Int) * 35910000191280442381596288388936034626534459319659611914764911889788233056041725695483000369053973452666124995888395250510120785033799) * (57003576528227067835580184959270031459355518241133990915152696325612670918298940068253365144236890639659285632772605312909003038763596643330987894663026835456 : Int) = (-7587126023021401056892308271866496030435478189359001066498977175072169957509145915153129125812298821975065955422211703591953086543311042716634262496581300155 : Int) * 35910000191280442381596288388936034626534459319659611914764911889788233056041725695483000369053973452666124995888395250510120785033799 * 740306188678273608254288116354156252718902834300441440456528523709255466471414806081212534340738839476094618607436432635181857646280475887415427203415932928 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P06LogY) * q11EdgeS004G019082P06LogP6) / ((1 : Rat) - (q11EdgeS004G019082P06LogY ^ 2))))) = N3.frac (-7587126023021401056892308271866496030435478189359001066498977175072169957509145915153129125812298821975065955422211703591953086543311042716634262496581300155) (57003576528227067835580184959270031459355518241133990915152696325612670918298940068253365144236890639659285632772605312909003038763596643330987894663026835456) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G019082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (57003576528227067835580184959270031459355518241133990915152696325612670918298940068253365144236890639659285632772605312909003038763596643330987894663026835456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (27181423439134153287687389831194892625501402969901080567909572756582580050610990556837732860678143806295054260622313171820165175802038499513143489200128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7587126023021401056892308271866496030435478189359001066498977175072169957509145915153129125812298821975065955422211703591953086543311042716634262496581300155 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 57003576528227067835580184959270031459355518241133990915152696325612670918298940068253365144236890639659285632772605312909003038763596643330987894663026835456) * (27181423439134153287687389831194892625501402969901080567909572756582580050610990556837732860678143806295054260622313171820165175802038499513143489200128000000000000000000000 : Int) = (15222903408695348124495766034201877728872600176279895047866293770009926891147995371622274386046917353303133299502680299474706212961748346410360894617550567306051434712021001 : Int) * 57003576528227067835580184959270031459355518241133990915152696325612670918298940068253365144236890639659285632772605312909003038763596643330987894663026835456 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P06LogY) * q11EdgeS004G019082P06LogP6) / ((1 : Rat) - (q11EdgeS004G019082P06LogY ^ 2))))) + ((q11EdgeS004G019082P06LogK : Rat) * L2.lo)) = N3.frac (15222903408695348124495766034201877728872600176279895047866293770009926891147995371622274386046917353303133299502680299474706212961748346410360894617550567306051434712021001) (27181423439134153287687389831194892625501402969901080567909572756582580050610990556837732860678143806295054260622313171820165175802038499513143489200128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (35910000191280442381596288388936034626534459319659611914764911889788233056041725695483000369053973452666124995888395250510120785033799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (740306188678273608254288116354156252718902834300441440456528523709255466471414806081212534340738839476094618607436432635181857646280475887415427203415932928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (57003576528227067835580184959270031459355518241133990915152696325612670918298940068253365144236890639659285632772605312909003038763596643330987894663026835456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4779589519318169632628815776350764791638609826331196260915994712501223339617298395832299186518429439305664605784972664061360939276120 : Int) * 740306188678273608254288116354156252718902834300441440456528523709255466471414806081212534340738839476094618607436432635181857646280475887415427203415932928 + (732697505393589977845643361358326296547572717127192296254957705929541526354566495015511285773250041881524172410560023242521151208060302734375 : Int) * 35910000191280442381596288388936034626534459319659611914764911889788233056041725695483000369053973452666124995888395250510120785033799) * (57003576528227067835580184959270031459355518241133990915152696325612670918298940068253365144236890639659285632772605312909003038763596643330987894663026835456 : Int) = (-7587126023021288221476477659009907801357829007109332740300539587458546694022432765758070522572066433237056874915761948869401860299731694459348221209960206405 : Int) * 35910000191280442381596288388936034626534459319659611914764911889788233056041725695483000369053973452666124995888395250510120785033799 * 740306188678273608254288116354156252718902834300441440456528523709255466471414806081212534340738839476094618607436432635181857646280475887415427203415932928 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P06LogY) * q11EdgeS004G019082P06LogP6) / ((1 : Rat) - (q11EdgeS004G019082P06LogY ^ 2))))) = N3.frac (-7587126023021288221476477659009907801357829007109332740300539587458546694022432765758070522572066433237056874915761948869401860299731694459348221209960206405) (57003576528227067835580184959270031459355518241133990915152696325612670918298940068253365144236890639659285632772605312909003038763596643330987894663026835456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (57003576528227067835580184959270031459355518241133990915152696325612670918298940068253365144236890639659285632772605312909003038763596643330987894663026835456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (962488639346 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (57003576528227067835580184959270031459355518241133990915152696325612670918298940068253365144236890639659285632772605312909003038763596643330987894663026835456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7587126023021288221476477659009907801357829007109332740300539587458546694022432765758070522572066433237056874915761948869401860299731694459348221209960206405 : Int) * 962488639346 + (1 : Int) * 57003576528227067835580184959270031459355518241133990915152696325612670918298940068253365144236890639659285632772605312909003038763596643330987894663026835456) * (57003576528227067835580184959270031459355518241133990915152696325612670918298940068253365144236890639659285632772605312909003038763596643330987894663026835456 : Int) = (-7587126022962063027330850813162854331570130525077887334888067097336575275361967351099001589295841534097584460283549515897476564146056419161275896233459404869 : Int) * 57003576528227067835580184959270031459355518241133990915152696325612670918298940068253365144236890639659285632772605312909003038763596643330987894663026835456 * 962488639346 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P06LogY) * q11EdgeS004G019082P06LogP6) / ((1 : Rat) - (q11EdgeS004G019082P06LogY ^ 2))))) + ((q11EdgeS004G019082P06LogUp - q11EdgeS004G019082P06LogDown) / q11EdgeS004G019082P06LogDown)) = N3.frac (-7587126022962063027330850813162854331570130525077887334888067097336575275361967351099001589295841534097584460283549515897476564146056419161275896233459404869) (57003576528227067835580184959270031459355518241133990915152696325612670918298940068253365144236890639659285632772605312909003038763596643330987894663026835456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G019082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (57003576528227067835580184959270031459355518241133990915152696325612670918298940068253365144236890639659285632772605312909003038763596643330987894663026835456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (27181423439134153287687389831194892625501402969901080567909572756582580050610990556837732860678143806295054260622313171820165175802038499513143489200128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7587126022962063027330850813162854331570130525077887334888067097336575275361967351099001589295841534097584460283549515897476564146056419161275896233459404869 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 57003576528227067835580184959270031459355518241133990915152696325612670918298940068253365144236890639659285632772605312909003038763596643330987894663026835456) * (27181423439134153287687389831194892625501402969901080567909572756582580050610990556837732860678143806295054260622313171820165175802038499513143489200128000000000000000000000 : Int) = (15222903408723642701912405855841829800396708991110858069655017522974294124930921578392093744603071713094762547302982365483338781335441444892620344243464898708511050369189879 : Int) * 57003576528227067835580184959270031459355518241133990915152696325612670918298940068253365144236890639659285632772605312909003038763596643330987894663026835456 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P06LogY) * q11EdgeS004G019082P06LogP6) / ((1 : Rat) - (q11EdgeS004G019082P06LogY ^ 2))))) + ((q11EdgeS004G019082P06LogUp - q11EdgeS004G019082P06LogDown) / q11EdgeS004G019082P06LogDown)) + ((q11EdgeS004G019082P06LogK : Rat) * L2.hi)) = N3.frac (15222903408723642701912405855841829800396708991110858069655017522974294124930921578392093744603071713094762547302982365483338781335441444892620344243464898708511050369189879) (27181423439134153287687389831194892625501402969901080567909572756582580050610990556837732860678143806295054260622313171820165175802038499513143489200128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (27181423439134153287687389831194892625501402969901080567909572756582580050610990556837732860678143806295054260622313171820165175802038499513143489200128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (615779351800 : Int) * 27181423439134153287687389831194892625501402969901080567909572756582580050610990556837732860678143806295054260622313171820165175802038499513143489200128000000000000000000000 ≤ (15222903408695348124495766034201877728872600176279895047866293770009926891147995371622274386046917353303133299502680299474706212961748346410360894617550567306051434712021001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20085544109348580198256270266580542350849646034977505604462161028040597326260749291810019569716512345465477790338047828640122035684120352513500919638460155394400604206923776 rfl
  have hInt115 : (15222903408695348124495766034201877728872600176279895047866293770009926891147995371622274386046917353303133299502680299474706212961748346410360894617550567306051434712021001 : Int) * 1099511627776 < ((615779351800 : Int)+1) * 27181423439134153287687389831194892625501402969901080567909572756582580050610990556837732860678143806295054260622313171820165175802038499513143489200128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7095879329785573089431119564614350274651756934923574963447411728541982724350241265027713290961631460829576470284265343180043140117918146999642569561667844605599395793076223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P06LogY) * q11EdgeS004G019082P06LogP6) / ((1 : Rat) - (q11EdgeS004G019082P06LogY ^ 2))))) + ((q11EdgeS004G019082P06LogK : Rat) * L2.lo))) = N3.frac (615779351800) 1099511627776 := root129_rdn_cert (615779351800 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (27181423439134153287687389831194892625501402969901080567909572756582580050610990556837732860678143806295054260622313171820165175802038499513143489200128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((615779351802 : Int)-1) * 27181423439134153287687389831194892625501402969901080567909572756582580050610990556837732860678143806295054260622313171820165175802038499513143489200128000000000000000000000 < (15222903408723642701912405855841829800396708991110858069655017522974294124930921578392093744603071713094762547302982365483338781335441444892620344243464898708511050369189879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24014337542818126150214892391481709947890565437659833819999710813961549117622992610525759946251806967171015511363129177266872628768244369547298223083417136711489617714479103 rfl
  have hInt119 : (15222903408723642701912405855841829800396708991110858069655017522974294124930921578392093744603071713094762547302982365483338781335441444892620344243464898708511050369189879 : Int) * 1099511627776 ≤ (615779351802 : Int) * 27181423439134153287687389831194892625501402969901080567909572756582580050610990556837732860678143806295054260622313171820165175802038499513143489200128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3167085896316027137472497439713182677610837532241246747909861942621030932987997946311972914426336839124038749259183994553292547033794129965845266116710863288510382285520896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P06LogY) * q11EdgeS004G019082P06LogP6) / ((1 : Rat) - (q11EdgeS004G019082P06LogY ^ 2))))) + ((q11EdgeS004G019082P06LogUp - q11EdgeS004G019082P06LogDown) / q11EdgeS004G019082P06LogDown)) + ((q11EdgeS004G019082P06LogK : Rat) * L2.hi))) = N3.frac (615779351802) 1099511627776 := root129_rup_cert (615779351802 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G019082P06LogPositive.lo = N3.frac (76972418975) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G019082P06LogPositive.hi = N3.frac (307889675901) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (615779351800 : Int) * 137438953472 = (76972418975 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P06LogY) * q11EdgeS004G019082P06LogP6) / ((1 : Rat) - (q11EdgeS004G019082P06LogY ^ 2))))) + ((q11EdgeS004G019082P06LogK : Rat) * L2.lo))) = q11EdgeS004G019082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (615779351802 : Int) * 549755813888 = (307889675901 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G019082P06LogY * q11EdgeS004G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P06LogY) * q11EdgeS004G019082P06LogP6) / ((1 : Rat) - (q11EdgeS004G019082P06LogY ^ 2))))) + ((q11EdgeS004G019082P06LogUp - q11EdgeS004G019082P06LogDown) / q11EdgeS004G019082P06LogDown)) + ((q11EdgeS004G019082P06LogK : Rat) * L2.hi))) = q11EdgeS004G019082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G019082P06LogValue : QI := ⟨((76972418975 : Rat) / 137438953472), ((307889675901 : Rat) / 549755813888)⟩
theorem q11EdgeS004G019082P06LogValue_exact : logI q11EdgeS004G019082P06LogArgument = q11EdgeS004G019082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G019082P06LogArgument q11EdgeS004G019082P06LogK q11EdgeS004G019082P06LogPositive q11EdgeS004G019082P06LogValue q11EdgeS004G019082P06LogK_exact q11EdgeS004G019082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P06LogArgument = N3.frac (91986932863781104565758983332424411616801) (52541244723610238664621815283570025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (52541244723610238664621815283570025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52541244723610238664621815283570024999999 rfl
  have hInt7 : (0 : Int) * 52541244723610238664621815283570025000000 < (91986932863781104565758983332424411616801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91986932863781104565758983332424411616800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G019082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082P06LogPositive.lo = N3.frac (76972418975) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G019082P06LogPositive.hi = N3.frac (307889675901) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G019082P06LogValue.lo = N3.frac (76972418975) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G019082P06LogValue.hi = N3.frac (307889675901) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (76972418975 : Int) * 137438953472 = (76972418975 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G019082P06LogPositive.lo = q11EdgeS004G019082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (307889675901 : Int) * 549755813888 = (307889675901 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G019082P06LogPositive.hi = q11EdgeS004G019082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G019082P06AtanMagnitude : Rat := ((247672570235935752849 : Rat) / 175057792790000000000)
def q11EdgeS004G019082P06AtanReduced : Rat := ((175057792790000000000 : Rat) / 247672570235935752849)
def q11EdgeS004G019082P06AtanRatio : Rat := ((-42786539547807258547 : Rat) / 1515863659313743011396)
def q11EdgeS004G019082P06AtanDown : Rat := ((-31034649757 : Rat) / 1099511627776)
def q11EdgeS004G019082P06AtanUp : Rat := ((-7758662439 : Rat) / 274877906944)
def q11EdgeS004G019082P06AtanIndex : Nat := 3
theorem q11EdgeS004G019082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G019082P06AtanArgument = q11EdgeS004G019082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G019082P06AtanArgument = N3.frac (247672570235935752849) (175057792790000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (0 : Int) * 175057792790000000000 ≤ (247672570235935752849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247672570235935752849 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G019082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G019082P06AtanMagnitude = N3.frac (247672570235935752849) (175057792790000000000) := rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (247672570235935752849 : Int) * 175057792790000000000 = (247672570235935752849 : Int) * 175057792790000000000 := rfl
  have hBridge11 : q11EdgeS004G019082P06AtanArgument = q11EdgeS004G019082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G019082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G019082P06AtanMagnitude = q11EdgeS004G019082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G019082P06AtanMagnitude = N3.frac (247672570235935752849) (175057792790000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (1 : Int) * 175057792790000000000 < (247672570235935752849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72614777445935752848 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G019082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (247672570235935752849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (247672570235935752849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175057792790000000000 * (247672570235935752849 : Int) = (175057792790000000000 : Int) * 1 * (247672570235935752849 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G019082P06AtanMagnitude) = N3.frac (175057792790000000000) (247672570235935752849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G019082P06AtanReduced = N3.frac (175057792790000000000) (247672570235935752849) := rfl
  have hInt14 : (247672570235935752849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (247672570235935752849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175057792790000000000 : Int) * 247672570235935752849 = (175057792790000000000 : Int) * 247672570235935752849 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G019082P06AtanMagnitude) = q11EdgeS004G019082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G019082P06AtanIndex_exact : atIdx q11EdgeS004G019082P06AtanReduced = q11EdgeS004G019082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G019082P06AtanReduced = N3.frac (175057792790000000000) (247672570235935752849) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (247672570235935752849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247672570235935752848 rfl
  have hInt12 : (1 : Int) * 247672570235935752849 ≤ (175057792790000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1152789772084064247151 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (247672570235935752849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247672570235935752848 rfl
  have hInt24 : (3 : Int) * 247672570235935752849 ≤ (175057792790000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 657444631612192741453 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (247672570235935752849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247672570235935752848 rfl
  have hInt36 : (5 : Int) * 247672570235935752849 ≤ (175057792790000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162099491140321235755 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G019082P06AtanIndex]
theorem q11EdgeS004G019082P06AtanRatio_exact : (q11EdgeS004G019082P06AtanReduced - (q11EdgeS004G019082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G019082P06AtanReduced * ((q11EdgeS004G019082P06AtanIndex : Rat) / 4)) = q11EdgeS004G019082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G019082P06AtanReduced = N3.frac (175057792790000000000) (247672570235935752849) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G019082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G019082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G019082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G019082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (247672570235935752849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (990690280943743011396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175057792790000000000 : Int) * 4 - (3 : Int) * 247672570235935752849) * (990690280943743011396 : Int) = (-42786539547807258547 : Int) * 247672570235935752849 * 4 := rfl
  have hBridge16 : (q11EdgeS004G019082P06AtanReduced - ((q11EdgeS004G019082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-42786539547807258547) (990690280943743011396) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (247672570235935752849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82557523411978584283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175057792790000000000 : Int) * (3 : Int) * (82557523411978584283 : Int) = (43764448197500000000 : Int) * 247672570235935752849 * 4 := rfl
  have hBridge22 : (q11EdgeS004G019082P06AtanReduced * ((q11EdgeS004G019082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (43764448197500000000) (82557523411978584283) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (82557523411978584283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82557523411978584283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 82557523411978584283 + (43764448197500000000 : Int) * 1) * (82557523411978584283 : Int) = (126321971609478584283 : Int) * 1 * 82557523411978584283 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G019082P06AtanReduced * ((q11EdgeS004G019082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (126321971609478584283) (82557523411978584283) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (990690280943743011396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82557523411978584283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1515863659313743011396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126321971609478584283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-42786539547807258547 : Int) * 82557523411978584283 * (1515863659313743011396 : Int) = (-42786539547807258547 : Int) * 990690280943743011396 * (126321971609478584283 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082P06AtanReduced - ((q11EdgeS004G019082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082P06AtanReduced * ((q11EdgeS004G019082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-42786539547807258547) (1515863659313743011396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G019082P06AtanRatio = N3.frac (-42786539547807258547) (1515863659313743011396) := rfl
  have hInt35 : (1515863659313743011396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1515863659313743011396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-42786539547807258547 : Int) * 1515863659313743011396 = (-42786539547807258547 : Int) * 1515863659313743011396 := rfl
  have hBridge38 : ((q11EdgeS004G019082P06AtanReduced - ((q11EdgeS004G019082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082P06AtanReduced * ((q11EdgeS004G019082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G019082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G019082P06AtanDown_exact : rdn q11EdgeS004G019082P06AtanRatio = q11EdgeS004G019082P06AtanDown := by
  have hBridge1 : q11EdgeS004G019082P06AtanRatio = N3.frac (-42786539547807258547) (1515863659313743011396) := rfl
  have hInt2 : 0 < (1515863659313743011396 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-31034649757 : Int) * 1515863659313743011396 ≤ (-42786539547807258547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1054627518861261029300 rfl
  have hInt4 : (-42786539547807258547 : Int) * 1099511627776 < ((-31034649757 : Int)+1) * 1515863659313743011396 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461236140452481982095 rfl
  have hBridge5 : (rdn q11EdgeS004G019082P06AtanRatio) = N3.frac (-31034649757) 1099511627776 := root129_rdn_cert (-31034649757 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082P06AtanDown = N3.frac (-31034649757) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-31034649757 : Int) * 1099511627776 = (-31034649757 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G019082P06AtanRatio) = q11EdgeS004G019082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G019082P06AtanUp_exact : rup q11EdgeS004G019082P06AtanRatio = q11EdgeS004G019082P06AtanUp := by
  have hBridge1 : q11EdgeS004G019082P06AtanRatio = N3.frac (-42786539547807258547) (1515863659313743011396) := rfl
  have hInt2 : 0 < (1515863659313743011396 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-31034649756 : Int)-1) * 1515863659313743011396 < (-42786539547807258547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054627518861261029299 rfl
  have hInt4 : (-42786539547807258547 : Int) * 1099511627776 ≤ (-31034649756 : Int) * 1515863659313743011396 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461236140452481982096 rfl
  have hBridge5 : (rup q11EdgeS004G019082P06AtanRatio) = N3.frac (-31034649756) 1099511627776 := root129_rup_cert (-31034649756 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082P06AtanUp = N3.frac (-7758662439) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-31034649756 : Int) * 274877906944 = (-7758662439 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G019082P06AtanRatio) = q11EdgeS004G019082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G019082P06AtanH0 : Rat := ((8945120810360459631829525485308549904668710528912394460638984981301189522525068403473137188578275760187045507413879247635533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G019082P06AtanH1 : Rat := ((2465886392856131450113313289206854764600021214297716637280877784866339636800030334836345028514466843 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G019082P06AtanH2 : Rat := ((1223728663323012053373069665704979236296640566491321340527094019904010049213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G019082P06AtanH3 : Rat := ((144599063564492330066033384485776736325635647401839 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G019082P06AtanH4 : Rat := ((13289515670391063980336495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G019082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082P06AtanP1 : Rat := ((963149485539660159049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G019082P06AtanP2 : Rat := ((927656931495312033817357966794791976584401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G019082P06AtanP3 : Rat := ((893472296327009552479158299346810059906842581011891927432394649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G019082P06AtanP4 : Rat := ((860547382551298043602091022854800825675242449617794374174451543419671027474276528801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G019082P06AtanP5 : Rat := ((828835768786783834113695663197431623289481450216634961504395585429673226975473485504296137773955289270249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G019082P06AtanP6 : Rat := ((798292744303859567441907363142318754844285550405908913598597832173899386225306315868298888793804932957555478389162378483833201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G019082P06AtanH6_exact : hsum (-q11EdgeS004G019082P06AtanDown ^ 2) 6 0 = q11EdgeS004G019082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G019082P06AtanDown = N3.frac (-31034649757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31034649757 : Int) * (-31034649757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (963149485539660159049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P06AtanDown ^ 2) = (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) := pow_two q11EdgeS004G019082P06AtanDown
  have hBridge8 : (q11EdgeS004G019082P06AtanDown ^ 2) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P06AtanDown ^ 2)) = N3.frac (-963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G019082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G019082P06AtanH5_exact : hsum (-q11EdgeS004G019082P06AtanDown ^ 2) 5 1 = q11EdgeS004G019082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G019082P06AtanDown = N3.frac (-31034649757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31034649757 : Int) * (-31034649757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (963149485539660159049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P06AtanDown ^ 2) = (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) := pow_two q11EdgeS004G019082P06AtanDown
  have hBridge8 : (q11EdgeS004G019082P06AtanDown ^ 2) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P06AtanDown ^ 2)) = N3.frac (-963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-963149485539660159049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P06AtanDown ^ 2)) * q11EdgeS004G019082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082P06AtanDown ^ 2)) * q11EdgeS004G019082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082P06AtanDown ^ 2)) * q11EdgeS004G019082P06AtanH6)) = q11EdgeS004G019082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P06AtanDown ^ 2) 5 0 q11EdgeS004G019082P06AtanH6 q11EdgeS004G019082P06AtanH5 q11EdgeS004G019082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8aa4cb8a7376fdba : q11EdgeS004G019082P06AtanH4 = N3.frac (13289515670391063980336495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G019082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P06AtanH4_exact : hsum (-q11EdgeS004G019082P06AtanDown ^ 2) 4 2 = q11EdgeS004G019082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G019082P06AtanDown = N3.frac (-31034649757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31034649757 : Int) * (-31034649757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (963149485539660159049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P06AtanDown ^ 2) = (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) := pow_two q11EdgeS004G019082P06AtanDown
  have hBridge8 : (q11EdgeS004G019082P06AtanDown ^ 2) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P06AtanDown ^ 2)) = N3.frac (-963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P06AtanH4 = N3.frac (13289515670391063980336495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8aa4cb8a7376fdba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-963149485539660159049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-963149485539660159049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P06AtanDown ^ 2)) * q11EdgeS004G019082P06AtanH5) = N3.frac (-963149485539660159049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-963149485539660159049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289515670391063980336495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082P06AtanDown ^ 2)) * q11EdgeS004G019082P06AtanH5)) = N3.frac (13289515670391063980336495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289515670391063980336495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289515670391063980336495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082P06AtanDown ^ 2)) * q11EdgeS004G019082P06AtanH5)) = q11EdgeS004G019082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P06AtanDown ^ 2) 4 1 q11EdgeS004G019082P06AtanH5 q11EdgeS004G019082P06AtanH4 q11EdgeS004G019082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7c3861d7c5da493e : q11EdgeS004G019082P06AtanH3 = N3.frac (144599063564492330066033384485776736325635647401839) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G019082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P06AtanH3_exact : hsum (-q11EdgeS004G019082P06AtanDown ^ 2) 3 3 = q11EdgeS004G019082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G019082P06AtanDown = N3.frac (-31034649757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31034649757 : Int) * (-31034649757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (963149485539660159049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P06AtanDown ^ 2) = (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) := pow_two q11EdgeS004G019082P06AtanDown
  have hBridge8 : (q11EdgeS004G019082P06AtanDown ^ 2) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P06AtanDown ^ 2)) = N3.frac (-963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P06AtanH3 = N3.frac (144599063564492330066033384485776736325635647401839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c3861d7c5da493e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P06AtanH4 = N3.frac (13289515670391063980336495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8aa4cb8a7376fdba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-963149485539660159049 : Int) * (13289515670391063980336495 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-12799790181008405161630564733611802900239193255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P06AtanDown ^ 2)) * q11EdgeS004G019082P06AtanH4) = N3.frac (-12799790181008405161630564733611802900239193255) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-12799790181008405161630564733611802900239193255 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144599063564492330066033384485776736325635647401839 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082P06AtanDown ^ 2)) * q11EdgeS004G019082P06AtanH4)) = N3.frac (144599063564492330066033384485776736325635647401839) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144599063564492330066033384485776736325635647401839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144599063564492330066033384485776736325635647401839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082P06AtanDown ^ 2)) * q11EdgeS004G019082P06AtanH4)) = q11EdgeS004G019082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P06AtanDown ^ 2) 3 2 q11EdgeS004G019082P06AtanH4 q11EdgeS004G019082P06AtanH3 q11EdgeS004G019082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_54d286ea6a962000 : q11EdgeS004G019082P06AtanH2 = N3.frac (1223728663323012053373069665704979236296640566491321340527094019904010049213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G019082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P06AtanH2_exact : hsum (-q11EdgeS004G019082P06AtanDown ^ 2) 2 4 = q11EdgeS004G019082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G019082P06AtanDown = N3.frac (-31034649757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31034649757 : Int) * (-31034649757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (963149485539660159049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P06AtanDown ^ 2) = (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) := pow_two q11EdgeS004G019082P06AtanDown
  have hBridge8 : (q11EdgeS004G019082P06AtanDown ^ 2) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P06AtanDown ^ 2)) = N3.frac (-963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P06AtanH2 = N3.frac (1223728663323012053373069665704979236296640566491321340527094019904010049213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_54d286ea6a962000
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P06AtanH3 = N3.frac (144599063564492330066033384485776736325635647401839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7c3861d7c5da493e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-963149485539660159049 : Int) * (144599063564492330066033384485776736325635647401839 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-139270513681657405631100461972659034361154808696519490235815518355091111 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P06AtanDown ^ 2)) * q11EdgeS004G019082P06AtanH3) = N3.frac (-139270513681657405631100461972659034361154808696519490235815518355091111) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-139270513681657405631100461972659034361154808696519490235815518355091111 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223728663323012053373069665704979236296640566491321340527094019904010049213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082P06AtanDown ^ 2)) * q11EdgeS004G019082P06AtanH3)) = N3.frac (1223728663323012053373069665704979236296640566491321340527094019904010049213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223728663323012053373069665704979236296640566491321340527094019904010049213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223728663323012053373069665704979236296640566491321340527094019904010049213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082P06AtanDown ^ 2)) * q11EdgeS004G019082P06AtanH3)) = q11EdgeS004G019082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P06AtanDown ^ 2) 2 3 q11EdgeS004G019082P06AtanH3 q11EdgeS004G019082P06AtanH2 q11EdgeS004G019082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6946db0337f7eec1 : q11EdgeS004G019082P06AtanH1 = N3.frac (2465886392856131450113313289206854764600021214297716637280877784866339636800030334836345028514466843) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G019082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P06AtanH1_exact : hsum (-q11EdgeS004G019082P06AtanDown ^ 2) 1 5 = q11EdgeS004G019082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G019082P06AtanDown = N3.frac (-31034649757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31034649757 : Int) * (-31034649757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (963149485539660159049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P06AtanDown ^ 2) = (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) := pow_two q11EdgeS004G019082P06AtanDown
  have hBridge8 : (q11EdgeS004G019082P06AtanDown ^ 2) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P06AtanDown ^ 2)) = N3.frac (-963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P06AtanH1 = N3.frac (2465886392856131450113313289206854764600021214297716637280877784866339636800030334836345028514466843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6946db0337f7eec1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P06AtanH2 = N3.frac (1223728663323012053373069665704979236296640566491321340527094019904010049213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_54d286ea6a962000
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-963149485539660159049 : Int) * (1223728663323012053373069665704979236296640566491321340527094019904010049213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1178633632519695052936781418977927766102509024217312007955272168324146476609500440176181897278437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P06AtanDown ^ 2)) * q11EdgeS004G019082P06AtanH2) = N3.frac (-1178633632519695052936781418977927766102509024217312007955272168324146476609500440176181897278437) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1178633632519695052936781418977927766102509024217312007955272168324146476609500440176181897278437 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465886392856131450113313289206854764600021214297716637280877784866339636800030334836345028514466843 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082P06AtanDown ^ 2)) * q11EdgeS004G019082P06AtanH2)) = N3.frac (2465886392856131450113313289206854764600021214297716637280877784866339636800030334836345028514466843) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465886392856131450113313289206854764600021214297716637280877784866339636800030334836345028514466843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465886392856131450113313289206854764600021214297716637280877784866339636800030334836345028514466843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082P06AtanDown ^ 2)) * q11EdgeS004G019082P06AtanH2)) = q11EdgeS004G019082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P06AtanDown ^ 2) 1 4 q11EdgeS004G019082P06AtanH2 q11EdgeS004G019082P06AtanH1 q11EdgeS004G019082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7bdea558c9655cec : q11EdgeS004G019082P06AtanH0 = N3.frac (8945120810360459631829525485308549904668710528912394460638984981301189522525068403473137188578275760187045507413879247635533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G019082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P06AtanH0_exact : hsum (-q11EdgeS004G019082P06AtanDown ^ 2) 0 6 = q11EdgeS004G019082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G019082P06AtanDown = N3.frac (-31034649757) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31034649757 : Int) * (-31034649757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (963149485539660159049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P06AtanDown ^ 2) = (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) := pow_two q11EdgeS004G019082P06AtanDown
  have hBridge8 : (q11EdgeS004G019082P06AtanDown ^ 2) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P06AtanDown ^ 2)) = N3.frac (-963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P06AtanH0 = N3.frac (8945120810360459631829525485308549904668710528912394460638984981301189522525068403473137188578275760187045507413879247635533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7bdea558c9655cec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P06AtanH1 = N3.frac (2465886392856131450113313289206854764600021214297716637280877784866339636800030334836345028514466843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6946db0337f7eec1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-963149485539660159049 : Int) * (2465886392856131450113313289206854764600021214297716637280877784866339636800030334836345028514466843 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2375017210678631328234445681886239883720043240865011319249689112154487763286335918583960537401825738358983471690816912307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P06AtanDown ^ 2)) * q11EdgeS004G019082P06AtanH1) = N3.frac (-2375017210678631328234445681886239883720043240865011319249689112154487763286335918583960537401825738358983471690816912307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2375017210678631328234445681886239883720043240865011319249689112154487763286335918583960537401825738358983471690816912307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945120810360459631829525485308549904668710528912394460638984981301189522525068403473137188578275760187045507413879247635533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082P06AtanDown ^ 2)) * q11EdgeS004G019082P06AtanH1)) = N3.frac (8945120810360459631829525485308549904668710528912394460638984981301189522525068403473137188578275760187045507413879247635533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945120810360459631829525485308549904668710528912394460638984981301189522525068403473137188578275760187045507413879247635533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945120810360459631829525485308549904668710528912394460638984981301189522525068403473137188578275760187045507413879247635533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082P06AtanDown ^ 2)) * q11EdgeS004G019082P06AtanH1)) = q11EdgeS004G019082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P06AtanDown ^ 2) 0 5 q11EdgeS004G019082P06AtanH1 q11EdgeS004G019082P06AtanH0 q11EdgeS004G019082P06AtanH1_exact hBridge33
theorem q11EdgeS004G019082P06AtanP0_exact : (q11EdgeS004G019082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G019082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G019082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c89220c486dce655 : q11EdgeS004G019082P06AtanP1 = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G019082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P06AtanP1_exact : (q11EdgeS004G019082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G019082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G019082P06AtanP1 = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c89220c486dce655
  have hBridge2 : q11EdgeS004G019082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082P06AtanDown = N3.frac (-31034649757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31034649757 : Int) * (-31034649757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (963149485539660159049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P06AtanDown ^ 2) = (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) := pow_two q11EdgeS004G019082P06AtanDown
  have hBridge10 : (q11EdgeS004G019082P06AtanDown ^ 2) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (963149485539660159049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (963149485539660159049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P06AtanP0 * (q11EdgeS004G019082P06AtanDown ^ 2)) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (963149485539660159049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (963149485539660159049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P06AtanP0 * (q11EdgeS004G019082P06AtanDown ^ 2)) = q11EdgeS004G019082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P06AtanDown ^ 2) 0 q11EdgeS004G019082P06AtanP0 q11EdgeS004G019082P06AtanP1 q11EdgeS004G019082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a7eeb0155142cfcf : q11EdgeS004G019082P06AtanP2 = N3.frac (927656931495312033817357966794791976584401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G019082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P06AtanP2_exact : (q11EdgeS004G019082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G019082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G019082P06AtanP2 = N3.frac (927656931495312033817357966794791976584401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a7eeb0155142cfcf
  have hBridge2 : q11EdgeS004G019082P06AtanP1 = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c89220c486dce655
  have hBridge3 : q11EdgeS004G019082P06AtanDown = N3.frac (-31034649757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31034649757 : Int) * (-31034649757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (963149485539660159049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P06AtanDown ^ 2) = (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) := pow_two q11EdgeS004G019082P06AtanDown
  have hBridge10 : (q11EdgeS004G019082P06AtanDown ^ 2) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (963149485539660159049 : Int) * (963149485539660159049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (927656931495312033817357966794791976584401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P06AtanP1 * (q11EdgeS004G019082P06AtanDown ^ 2)) = N3.frac (927656931495312033817357966794791976584401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (927656931495312033817357966794791976584401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (927656931495312033817357966794791976584401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P06AtanP1 * (q11EdgeS004G019082P06AtanDown ^ 2)) = q11EdgeS004G019082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P06AtanDown ^ 2) 1 q11EdgeS004G019082P06AtanP1 q11EdgeS004G019082P06AtanP2 q11EdgeS004G019082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cc199246e4fb3cd0 : q11EdgeS004G019082P06AtanP3 = N3.frac (893472296327009552479158299346810059906842581011891927432394649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G019082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P06AtanP3_exact : (q11EdgeS004G019082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G019082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G019082P06AtanP3 = N3.frac (893472296327009552479158299346810059906842581011891927432394649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc199246e4fb3cd0
  have hBridge2 : q11EdgeS004G019082P06AtanP2 = N3.frac (927656931495312033817357966794791976584401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a7eeb0155142cfcf
  have hBridge3 : q11EdgeS004G019082P06AtanDown = N3.frac (-31034649757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31034649757 : Int) * (-31034649757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (963149485539660159049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P06AtanDown ^ 2) = (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) := pow_two q11EdgeS004G019082P06AtanDown
  have hBridge10 : (q11EdgeS004G019082P06AtanDown ^ 2) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (927656931495312033817357966794791976584401 : Int) * (963149485539660159049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (893472296327009552479158299346810059906842581011891927432394649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P06AtanP2 * (q11EdgeS004G019082P06AtanDown ^ 2)) = N3.frac (893472296327009552479158299346810059906842581011891927432394649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (893472296327009552479158299346810059906842581011891927432394649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (893472296327009552479158299346810059906842581011891927432394649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P06AtanP2 * (q11EdgeS004G019082P06AtanDown ^ 2)) = q11EdgeS004G019082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P06AtanDown ^ 2) 2 q11EdgeS004G019082P06AtanP2 q11EdgeS004G019082P06AtanP3 q11EdgeS004G019082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5d1992e94c1a3468 : q11EdgeS004G019082P06AtanP4 = N3.frac (860547382551298043602091022854800825675242449617794374174451543419671027474276528801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G019082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P06AtanP4_exact : (q11EdgeS004G019082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G019082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G019082P06AtanP4 = N3.frac (860547382551298043602091022854800825675242449617794374174451543419671027474276528801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d1992e94c1a3468
  have hBridge2 : q11EdgeS004G019082P06AtanP3 = N3.frac (893472296327009552479158299346810059906842581011891927432394649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc199246e4fb3cd0
  have hBridge3 : q11EdgeS004G019082P06AtanDown = N3.frac (-31034649757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31034649757 : Int) * (-31034649757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (963149485539660159049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P06AtanDown ^ 2) = (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) := pow_two q11EdgeS004G019082P06AtanDown
  have hBridge10 : (q11EdgeS004G019082P06AtanDown ^ 2) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (893472296327009552479158299346810059906842581011891927432394649 : Int) * (963149485539660159049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (860547382551298043602091022854800825675242449617794374174451543419671027474276528801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P06AtanP3 * (q11EdgeS004G019082P06AtanDown ^ 2)) = N3.frac (860547382551298043602091022854800825675242449617794374174451543419671027474276528801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (860547382551298043602091022854800825675242449617794374174451543419671027474276528801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (860547382551298043602091022854800825675242449617794374174451543419671027474276528801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P06AtanP3 * (q11EdgeS004G019082P06AtanDown ^ 2)) = q11EdgeS004G019082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P06AtanDown ^ 2) 3 q11EdgeS004G019082P06AtanP3 q11EdgeS004G019082P06AtanP4 q11EdgeS004G019082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e31c6553a5411a2e : q11EdgeS004G019082P06AtanP5 = N3.frac (828835768786783834113695663197431623289481450216634961504395585429673226975473485504296137773955289270249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G019082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P06AtanP5_exact : (q11EdgeS004G019082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G019082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G019082P06AtanP5 = N3.frac (828835768786783834113695663197431623289481450216634961504395585429673226975473485504296137773955289270249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e31c6553a5411a2e
  have hBridge2 : q11EdgeS004G019082P06AtanP4 = N3.frac (860547382551298043602091022854800825675242449617794374174451543419671027474276528801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d1992e94c1a3468
  have hBridge3 : q11EdgeS004G019082P06AtanDown = N3.frac (-31034649757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31034649757 : Int) * (-31034649757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (963149485539660159049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P06AtanDown ^ 2) = (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) := pow_two q11EdgeS004G019082P06AtanDown
  have hBridge10 : (q11EdgeS004G019082P06AtanDown ^ 2) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (860547382551298043602091022854800825675242449617794374174451543419671027474276528801 : Int) * (963149485539660159049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (828835768786783834113695663197431623289481450216634961504395585429673226975473485504296137773955289270249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P06AtanP4 * (q11EdgeS004G019082P06AtanDown ^ 2)) = N3.frac (828835768786783834113695663197431623289481450216634961504395585429673226975473485504296137773955289270249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (828835768786783834113695663197431623289481450216634961504395585429673226975473485504296137773955289270249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (828835768786783834113695663197431623289481450216634961504395585429673226975473485504296137773955289270249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P06AtanP4 * (q11EdgeS004G019082P06AtanDown ^ 2)) = q11EdgeS004G019082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P06AtanDown ^ 2) 4 q11EdgeS004G019082P06AtanP4 q11EdgeS004G019082P06AtanP5 q11EdgeS004G019082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_454cf5f841bfd82b : q11EdgeS004G019082P06AtanP6 = N3.frac (798292744303859567441907363142318754844285550405908913598597832173899386225306315868298888793804932957555478389162378483833201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G019082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P06AtanP6_exact : (q11EdgeS004G019082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G019082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G019082P06AtanP6 = N3.frac (798292744303859567441907363142318754844285550405908913598597832173899386225306315868298888793804932957555478389162378483833201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_454cf5f841bfd82b
  have hBridge2 : q11EdgeS004G019082P06AtanP5 = N3.frac (828835768786783834113695663197431623289481450216634961504395585429673226975473485504296137773955289270249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e31c6553a5411a2e
  have hBridge3 : q11EdgeS004G019082P06AtanDown = N3.frac (-31034649757) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31034649757 : Int) * (-31034649757 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (963149485539660159049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P06AtanDown ^ 2) = (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanDown) := pow_two q11EdgeS004G019082P06AtanDown
  have hBridge10 : (q11EdgeS004G019082P06AtanDown ^ 2) = N3.frac (963149485539660159049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (828835768786783834113695663197431623289481450216634961504395585429673226975473485504296137773955289270249 : Int) * (963149485539660159049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (798292744303859567441907363142318754844285550405908913598597832173899386225306315868298888793804932957555478389162378483833201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P06AtanP5 * (q11EdgeS004G019082P06AtanDown ^ 2)) = N3.frac (798292744303859567441907363142318754844285550405908913598597832173899386225306315868298888793804932957555478389162378483833201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (798292744303859567441907363142318754844285550405908913598597832173899386225306315868298888793804932957555478389162378483833201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (798292744303859567441907363142318754844285550405908913598597832173899386225306315868298888793804932957555478389162378483833201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P06AtanP5 * (q11EdgeS004G019082P06AtanDown ^ 2)) = q11EdgeS004G019082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P06AtanDown ^ 2) 5 q11EdgeS004G019082P06AtanP5 q11EdgeS004G019082P06AtanP6 q11EdgeS004G019082P06AtanP5_exact hBridge19
def q11EdgeS004G019082P06AtanSeries : QI := ⟨((-4362908091919647825424124193570748914631485925944662760141192263132777238356601784370838381570657679643685828064579334541974421747747556906323849420562152212533 : Rat) / (45045 * 2 ^ 520)), ((-4362908091779028661803451404947604122895462059570229531439836526173205081555013287015534155968913104236313047466646294409594619517801740703181734575627058886603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G019082P06AtanShifted : QI := ⟨((9072336783601256704765445988474078433688738913301603377644925813974585734536354995986052538851683718147404065967002184719238320324947723132049264780126794517761488927637200859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9072336783614667193254147350504435455882810084787670568524490728058738886323605066616584862874913153480780295263183925513120304883364132035961160038044075805545941227917451301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G019082P06AtanPositive : QI := ⟨((14089036194845829736718821277360963001046622729144255989363291598613878267861096585992021084824974198005896530734669168897108910576367963371142611940570868337938978504228560859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((14089036194859240225281247579357660878508065965577122782148655833180036346369484086460498582277727916001631210685261086070421740478047343974359602859042853390767022567140532261 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G019082P06AtanValue : QI := ⟨((1050598286513 : Rat) / 1099511627776), ((1050598286515 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8365cafebdb3a885 : q11EdgeS004G019082P06AtanSeries.lo = N3.frac (-4362908091919647825424124193570748914631485925944662760141192263132777238356601784370838381570657679643685828064579334541974421747747556906323849420562152212533) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f466a2148fec10e9 : q11EdgeS004G019082P06AtanSeries.hi = N3.frac (-4362908091779028661803451404947604122895462059570229531439836526173205081555013287015534155968913104236313047466646294409594619517801740703181734575627058886603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P06AtanSeries_exact : atser q11EdgeS004G019082P06AtanRatio = q11EdgeS004G019082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G019082P06AtanRatio q11EdgeS004G019082P06AtanDown q11EdgeS004G019082P06AtanUp q11EdgeS004G019082P06AtanH0 q11EdgeS004G019082P06AtanP6 q11EdgeS004G019082P06AtanSeries
    q11EdgeS004G019082P06AtanDown_exact q11EdgeS004G019082P06AtanUp_exact q11EdgeS004G019082P06AtanH0_exact q11EdgeS004G019082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P06AtanDown = N3.frac (-31034649757) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G019082P06AtanUp = N3.frac (-7758662439) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G019082P06AtanH0 = N3.frac (8945120810360459631829525485308549904668710528912394460638984981301189522525068403473137188578275760187045507413879247635533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7bdea558c9655cec
  have hBridge7 : q11EdgeS004G019082P06AtanP6 = N3.frac (798292744303859567441907363142318754844285550405908913598597832173899386225306315868298888793804932957555478389162378483833201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_454cf5f841bfd82b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-31034649757 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31034649756 rfl
  have hBridge11 : q11EdgeS004G019082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-31034649757 : Int) * (8945120810360459631829525485308549904668710528912394460638984981301189522525068403473137188578275760187045507413879247635533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-277608691383588881595366492568056295368949170381614384222157821314665610959043560154255975005538448996367882131210089291059437043015481 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanH0) = N3.frac (-277608691383588881595366492568056295368949170381614384222157821314665610959043560154255975005538448996367882131210089291059437043015481) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G019082P06AtanDown) = N3.frac (31034649757) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-31034649757) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (31034649757 : Int) * (798292744303859567441907363142318754844285550405908913598597832173899386225306315868298888793804932957555478389162378483833201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (24774735723024638458873115459161273501444749129743352316776858207816433368459651803012667353108028285716600418704236960846836079843182157 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G019082P06AtanDown) * q11EdgeS004G019082P06AtanP6) = N3.frac (24774735723024638458873115459161273501444749129743352316776858207816433368459651803012667353108028285716600418704236960846836079843182157) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (24774735723024638458873115459161273501444749129743352316776858207816433368459651803012667353108028285716600418704236960846836079843182157 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (24774735723024638458873115459161273501444749129743352316776858207816433368459651803012667353108028285716600418704236960846836079843182157 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G019082P06AtanDown) * q11EdgeS004G019082P06AtanP6) / (13 : Rat)) = N3.frac (24774735723024638458873115459161273501444749129743352316776858207816433368459651803012667353108028285716600418704236960846836079843182157) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-277608691383588881595366492568056295368949170381614384222157821314665610959043560154255975005538448996367882131210089291059437043015481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (24774735723024638458873115459161273501444749129743352316776858207816433368459651803012667353108028285716600418704236960846836079843182157 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4362908091919647825424124193570748914631485925944662760141192263132777238356601784370838381570657679643685828064579334541974421747747556906323849420562152212533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanH0) - (((-q11EdgeS004G019082P06AtanDown) * q11EdgeS004G019082P06AtanP6) / (13 : Rat))) = N3.frac (-4362908091919647825424124193570748914631485925944662760141192263132777238356601784370838381570657679643685828064579334541974421747747556906323849420562152212533) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-277608691383588881595366492568056295368949170381614384222157821314665610959043560154255975005538448996367882131210089291059437043015481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (24774735723024638458873115459161273501444749129743352316776858207816433368459651803012667353108028285716600418704236960846836079843182157 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4362908091919647825252435275010188170111495235812675134776180151663655806801338156990670498327232292648808043307540698521958380846127194767655275387248899864523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanH0) + (((-q11EdgeS004G019082P06AtanDown) * q11EdgeS004G019082P06AtanP6) / (13 : Rat))) = N3.frac (-4362908091919647825252435275010188170111495235812675134776180151663655806801338156990670498327232292648808043307540698521958380846127194767655275387248899864523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-7758662439 : Int) * 1099511627776 - (-31034649757 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G019082P06AtanUp - q11EdgeS004G019082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-4362908091919647825252435275010188170111495235812675134776180151663655806801338156990670498327232292648808043307540698521958380846127194767655275387248899864523 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4362908091779028661803451404947604122895462059570229531439836526173205081555013287015534155968913104236313047466646294409594619517801740703181734575627058886603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanH0) + (((-q11EdgeS004G019082P06AtanDown) * q11EdgeS004G019082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G019082P06AtanUp - q11EdgeS004G019082P06AtanDown)) = N3.frac (-4362908091779028661803451404947604122895462059570229531439836526173205081555013287015534155968913104236313047466646294409594619517801740703181734575627058886603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G019082P06AtanSeries.lo = N3.frac (-4362908091919647825424124193570748914631485925944662760141192263132777238356601784370838381570657679643685828064579334541974421747747556906323849420562152212533) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8365cafebdb3a885
  have hBridge53 : q11EdgeS004G019082P06AtanSeries.hi = N3.frac (-4362908091779028661803451404947604122895462059570229531439836526173205081555013287015534155968913104236313047466646294409594619517801740703181734575627058886603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f466a2148fec10e9
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-4362908091919647825424124193570748914631485925944662760141192263132777238356601784370838381570657679643685828064579334541974421747747556906323849420562152212533 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-4362908091919647825424124193570748914631485925944662760141192263132777238356601784370838381570657679643685828064579334541974421747747556906323849420562152212533 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanH0) - (((-q11EdgeS004G019082P06AtanDown) * q11EdgeS004G019082P06AtanP6) / (13 : Rat))) = q11EdgeS004G019082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-4362908091779028661803451404947604122895462059570229531439836526173205081555013287015534155968913104236313047466646294409594619517801740703181734575627058886603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-4362908091779028661803451404947604122895462059570229531439836526173205081555013287015534155968913104236313047466646294409594619517801740703181734575627058886603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G019082P06AtanDown * q11EdgeS004G019082P06AtanH0) + (((-q11EdgeS004G019082P06AtanDown) * q11EdgeS004G019082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G019082P06AtanUp - q11EdgeS004G019082P06AtanDown)) = q11EdgeS004G019082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1e9a6881ff9e41a4 : q11EdgeS004G019082P06AtanShifted.lo = N3.frac (9072336783601256704765445988474078433688738913301603377644925813974585734536354995986052538851683718147404065967002184719238320324947723132049264780126794517761488927637200859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_23692d220a741a76 : q11EdgeS004G019082P06AtanShifted.hi = N3.frac (9072336783614667193254147350504435455882810084787670568524490728058738886323605066616584862874913153480780295263183925513120304883364132035961160038044075805545941227917451301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P06AtanShifted_exact : atanS q11EdgeS004G019082P06AtanReduced = q11EdgeS004G019082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G019082P06AtanReduced q11EdgeS004G019082P06AtanRatio q11EdgeS004G019082P06AtanIndex q11EdgeS004G019082P06AtanSeries q11EdgeS004G019082P06AtanShifted
    q11EdgeS004G019082P06AtanIndex_exact q11EdgeS004G019082P06AtanRatio_exact q11EdgeS004G019082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G019082P06AtanSeries.lo = N3.frac (-4362908091919647825424124193570748914631485925944662760141192263132777238356601784370838381570657679643685828064579334541974421747747556906323849420562152212533) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8365cafebdb3a885
  have hBridge9 : q11EdgeS004G019082P06AtanSeries.hi = N3.frac (-4362908091779028661803451404947604122895462059570229531439836526173205081555013287015534155968913104236313047466646294409594619517801740703181734575627058886603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f466a2148fec10e9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-4362908091919647825424124193570748914631485925944662760141192263132777238356601784370838381570657679643685828064579334541974421747747556906323849420562152212533 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9072336783601256704765445988474078433688738913301603377644925813974585734536354995986052538851683718147404065967002184719238320324947723132049264780126794517761488927637200859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G019082P06AtanSeries.lo) = N3.frac (9072336783601256704765445988474078433688738913301603377644925813974585734536354995986052538851683718147404065967002184719238320324947723132049264780126794517761488927637200859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-4362908091779028661803451404947604122895462059570229531439836526173205081555013287015534155968913104236313047466646294409594619517801740703181734575627058886603 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9072336783614667193254147350504435455882810084787670568524490728058738886323605066616584862874913153480780295263183925513120304883364132035961160038044075805545941227917451301 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G019082P06AtanSeries.hi) = N3.frac (9072336783614667193254147350504435455882810084787670568524490728058738886323605066616584862874913153480780295263183925513120304883364132035961160038044075805545941227917451301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G019082P06AtanShifted.lo = N3.frac (9072336783601256704765445988474078433688738913301603377644925813974585734536354995986052538851683718147404065967002184719238320324947723132049264780126794517761488927637200859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e9a6881ff9e41a4
  have hBridge21 : q11EdgeS004G019082P06AtanShifted.hi = N3.frac (9072336783614667193254147350504435455882810084787670568524490728058738886323605066616584862874913153480780295263183925513120304883364132035961160038044075805545941227917451301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23692d220a741a76
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9072336783601256704765445988474078433688738913301603377644925813974585734536354995986052538851683718147404065967002184719238320324947723132049264780126794517761488927637200859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9072336783601256704765445988474078433688738913301603377644925813974585734536354995986052538851683718147404065967002184719238320324947723132049264780126794517761488927637200859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G019082P06AtanSeries.lo) = q11EdgeS004G019082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9072336783614667193254147350504435455882810084787670568524490728058738886323605066616584862874913153480780295263183925513120304883364132035961160038044075805545941227917451301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9072336783614667193254147350504435455882810084787670568524490728058738886323605066616584862874913153480780295263183925513120304883364132035961160038044075805545941227917451301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G019082P06AtanSeries.hi) = q11EdgeS004G019082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G019082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_048fe4f44547dd03 : q11EdgeS004G019082P06AtanPositive.lo = N3.frac (14089036194845829736718821277360963001046622729144255989363291598613878267861096585992021084824974198005896530734669168897108910576367963371142611940570868337938978504228560859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b879aaaebb6d69a : q11EdgeS004G019082P06AtanPositive.hi = N3.frac (14089036194859240225281247579357660878508065965577122782148655833180036346369484086460498582277727916001631210685261086070421740478047343974359602859042853390767022567140532261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P06AtanPositive_exact : atanP q11EdgeS004G019082P06AtanMagnitude = q11EdgeS004G019082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G019082P06AtanMagnitude q11EdgeS004G019082P06AtanReduced q11EdgeS004G019082P06AtanShifted q11EdgeS004G019082P06AtanPositive
    q11EdgeS004G019082P06AtanReduced_exact q11EdgeS004G019082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P06AtanMagnitude = N3.frac (247672570235935752849) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (1 : Int) * 175057792790000000000 < (247672570235935752849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72614777445935752848 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G019082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G019082P06AtanShifted.lo = N3.frac (9072336783601256704765445988474078433688738913301603377644925813974585734536354995986052538851683718147404065967002184719238320324947723132049264780126794517761488927637200859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e9a6881ff9e41a4
  have hBridge24 : q11EdgeS004G019082P06AtanShifted.hi = N3.frac (9072336783614667193254147350504435455882810084787670568524490728058738886323605066616584862874913153480780295263183925513120304883364132035961160038044075805545941227917451301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23692d220a741a76
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9072336783614667193254147350504435455882810084787670568524490728058738886323605066616584862874913153480780295263183925513120304883364132035961160038044075805545941227917451301 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14089036194845829736718821277360963001046622729144255989363291598613878267861096585992021084824974198005896530734669168897108910576367963371142611940570868337938978504228560859 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082P06AtanShifted.hi) = N3.frac (14089036194845829736718821277360963001046622729144255989363291598613878267861096585992021084824974198005896530734669168897108910576367963371142611940570868337938978504228560859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9072336783601256704765445988474078433688738913301603377644925813974585734536354995986052538851683718147404065967002184719238320324947723132049264780126794517761488927637200859 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14089036194859240225281247579357660878508065965577122782148655833180036346369484086460498582277727916001631210685261086070421740478047343974359602859042853390767022567140532261 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082P06AtanShifted.lo) = N3.frac (14089036194859240225281247579357660878508065965577122782148655833180036346369484086460498582277727916001631210685261086070421740478047343974359602859042853390767022567140532261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G019082P06AtanPositive.lo = N3.frac (14089036194845829736718821277360963001046622729144255989363291598613878267861096585992021084824974198005896530734669168897108910576367963371142611940570868337938978504228560859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_048fe4f44547dd03
  have hBridge46 : q11EdgeS004G019082P06AtanPositive.hi = N3.frac (14089036194859240225281247579357660878508065965577122782148655833180036346369484086460498582277727916001631210685261086070421740478047343974359602859042853390767022567140532261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b879aaaebb6d69a
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (14089036194845829736718821277360963001046622729144255989363291598613878267861096585992021084824974198005896530734669168897108910576367963371142611940570868337938978504228560859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14089036194845829736718821277360963001046622729144255989363291598613878267861096585992021084824974198005896530734669168897108910576367963371142611940570868337938978504228560859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082P06AtanShifted.hi) = q11EdgeS004G019082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (14089036194859240225281247579357660878508065965577122782148655833180036346369484086460498582277727916001631210685261086070421740478047343974359602859042853390767022567140532261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14089036194859240225281247579357660878508065965577122782148655833180036346369484086460498582277727916001631210685261086070421740478047343974359602859042853390767022567140532261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082P06AtanShifted.lo) = q11EdgeS004G019082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G019082P06AtanValue_exact : atanI q11EdgeS004G019082P06AtanArgument = q11EdgeS004G019082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G019082P06AtanArgument q11EdgeS004G019082P06AtanMagnitude q11EdgeS004G019082P06AtanPositive q11EdgeS004G019082P06AtanValue
    q11EdgeS004G019082P06AtanMagnitude_exact q11EdgeS004G019082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P06AtanArgument = N3.frac (247672570235935752849) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (0 : Int) * 175057792790000000000 ≤ (247672570235935752849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247672570235935752849 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G019082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082P06AtanPositive.lo = N3.frac (14089036194845829736718821277360963001046622729144255989363291598613878267861096585992021084824974198005896530734669168897108910576367963371142611940570868337938978504228560859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_048fe4f44547dd03
  have hBridge10 : q11EdgeS004G019082P06AtanPositive.hi = N3.frac (14089036194859240225281247579357660878508065965577122782148655833180036346369484086460498582277727916001631210685261086070421740478047343974359602859042853390767022567140532261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b879aaaebb6d69a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1050598286513 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (14089036194845829736718821277360963001046622729144255989363291598613878267861096585992021084824974198005896530734669168897108910576367963371142611940570868337938978504228560859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7620467503452317977133553715023081381936205575047854186498824820900227168591066538261786326632976592070635920832214170511630032721507165419876813663583416143018649228970819584 rfl
  have hInt13 : (14089036194845829736718821277360963001046622729144255989363291598613878267861096585992021084824974198005896530734669168897108910576367963371142611940570868337938978504228560859 : Int) * 1099511627776 < ((1050598286513 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7124520489815853076340859274336838999223658521353131157728661146688807517313789994209903804249058683815533147820380169349389099389433587588841538862760775856981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G019082P06AtanPositive.lo) = N3.frac (1050598286513) 1099511627776 := root129_rdn_cert (1050598286513 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1050598286515 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (14089036194859240225281247579357660878508065965577122782148655833180036346369484086460498582277727916001631210685261086070421740478047343974359602859042853390767022567140532261 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7620467618728920424084582950178796569303336560259191379160092916600735191753865806494230322877243493674176958117378142311112703709120879320900053226143303977612876039151681535 rfl
  have hInt17 : (14089036194859240225281247579357660878508065965577122782148655833180036346369484086460498582277727916001631210685261086070421740478047343974359602859042853390767022567140532261 : Int) * 1099511627776 ≤ (1050598286515 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7124520374539250629389830039181123811856527536141793965067393050988299494150990725977459808004791782211992110535216197549906428401819873687818299300200888022387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G019082P06AtanPositive.hi) = N3.frac (1050598286515) 1099511627776 := root129_rup_cert (1050598286515 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G019082P06AtanValue.lo = N3.frac (1050598286513) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G019082P06AtanValue.hi = N3.frac (1050598286515) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1050598286513 : Int) * 1099511627776 = (1050598286513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G019082P06AtanPositive.lo) = q11EdgeS004G019082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1050598286515 : Int) * 1099511627776 = (1050598286515 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G019082P06AtanPositive.hi) = q11EdgeS004G019082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G019082P06 : EV := ⟨⟨((-26497887383 : Rat) / 549755813888), ((-26497887381 : Rat) / 549755813888)⟩, ⟨((76972418975 : Rat) / 274877906944), ((307889675901 : Rat) / 1099511627776)⟩, ⟨((1050598286513 : Rat) / 1099511627776), ((1050598286515 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G019082P06AtU_exact : edge q11EdgeS004G019082P06U q11EdgeS004G019082Y = q11EdgeS004G019082P06 := by
  refine q11Edge082_exact q11EdgeS004G019082P06U q11EdgeS004G019082Y q11EdgeS004G019082P06LogArgument q11EdgeS004G019082P06AtanArgument q11EdgeS004G019082P06LogValue q11EdgeS004G019082P06AtanValue q11EdgeS004G019082P06
    q11EdgeS004G019082P06LogArgument_exact q11EdgeS004G019082P06AtanArgument_exact q11EdgeS004G019082P06LogValue_exact q11EdgeS004G019082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P06U = N3.frac (247672570235935752849) (229218770443457005000) := rfl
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
  have hInt18 : (0 : Int) * 229218770443457005000 ≤ (247672570235935752849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247672570235935752849 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G019082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (45843754088691401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45843754088691400 rfl
  have hInt22 : (0 : Int) * 45843754088691401 ≤ (35011558558000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35011558558000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G019082P06LogValue.lo = N3.frac (76972418975) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G019082P06LogValue.hi = N3.frac (307889675901) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (76972418975 : Int) * (274877906944 : Int) = (76972418975 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P06LogValue.lo) = N3.frac (76972418975) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (307889675901 : Int) * (1099511627776 : Int) = (307889675901 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P06LogValue.hi) = N3.frac (307889675901) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G019082P06AtanValue.lo = N3.frac (1050598286513) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G019082P06AtanValue.hi = N3.frac (1050598286515) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((76972418975 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-197905487969 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P06LogValue.lo) - (1 : Rat)) = N3.frac (-197905487969) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (63007175851774672234054942720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (247672570235935752849 : Int) * (-197905487969 : Int) * (63007175851774672234054942720000 : Int) = (-49015760869079290626914726973681 : Int) * 229218770443457005000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P06LogValue.lo) - (1 : Rat))) = N3.frac (-49015760869079290626914726973681) (63007175851774672234054942720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35011558558000000 : Int) * (1050598286513 : Int) * (393794849073591701462843392 : Int) = (287367839290502821314484375 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G019082Y * q11EdgeS004G019082P06AtanValue.lo) = N3.frac (287367839290502821314484375) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (63007175851774672234054942720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (63007175851774672234054942720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-49015760869079290626914726973681 : Int) * 393794849073591701462843392 + (287367839290502821314484375 : Int) * 63007175851774672234054942720000) * (63007175851774672234054942720000 : Int) = (-3036906582598839216597226973681 : Int) * 63007175851774672234054942720000 * 393794849073591701462843392 := rfl
  have hBridge57 : ((q11EdgeS004G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P06AtanValue.lo)) = N3.frac (-3036906582598839216597226973681) (63007175851774672234054942720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((307889675901 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-791621951875 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P06LogValue.hi) - (1 : Rat)) = N3.frac (-791621951875) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (403245925451357902297951633408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (247672570235935752849 : Int) * (-791621951875 : Int) * (403245925451357902297951633408 : Int) = (-313700869561711183899876755427 : Int) * 229218770443457005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P06LogValue.hi) - (1 : Rat))) = N3.frac (-313700869561711183899876755427) (403245925451357902297951633408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35011558558000000 : Int) * (1050598286515 : Int) * (393794849073591701462843392 : Int) = (287367839291049876916953125 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G019082Y * q11EdgeS004G019082P06AtanValue.hi) = N3.frac (287367839291049876916953125) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (403245925451357902297951633408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (403245925451357902297951633408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-313700869561711183899876755427 : Int) * 393794849073591701462843392 + (287367839291049876916953125 : Int) * 403245925451357902297951633408) * (403245925451357902297951633408 : Int) = (-19436202127676109936916755427 : Int) * 403245925451357902297951633408 * 393794849073591701462843392 := rfl
  have hBridge77 : ((q11EdgeS004G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P06AtanValue.hi)) = N3.frac (-19436202127676109936916755427) (403245925451357902297951633408) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (63007175851774672234054942720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-52995774766 : Int) * 63007175851774672234054942720000 ≤ (-3036906582598839216597226973681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45505627650528113658420782956544 rfl
  have hInt80 : (-3036906582598839216597226973681 : Int) * 1099511627776 < ((-52995774766 : Int)+1) * 63007175851774672234054942720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17501548201246558575634159763455 rfl
  have hBridge81 : (rdn ((q11EdgeS004G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P06AtanValue.lo))) = N3.frac (-52995774766) 1099511627776 := root129_rdn_cert (-52995774766 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (403245925451357902297951633408 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-52995774762 : Int)-1) * 403245925451357902297951633408 < (-19436202127676109936916755427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133138285835534446209062141951 rfl
  have hInt84 : (-19436202127676109936916755427 : Int) * 1099511627776 ≤ (-52995774762 : Int) * 403245925451357902297951633408 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 270107639615823456088889491456 rfl
  have hBridge85 : (rup ((q11EdgeS004G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P06AtanValue.hi))) = N3.frac (-52995774762) 1099511627776 := root129_rup_cert (-52995774762 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G019082P06.g.lo = N3.frac (-26497887383) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-52995774766 : Int) * 549755813888 = (-26497887383 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P06AtanValue.lo))) = q11EdgeS004G019082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G019082P06.g.hi = N3.frac (-26497887381) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-52995774762 : Int) * 549755813888 = (-26497887381 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P06AtanValue.hi))) = q11EdgeS004G019082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G019082P06.l.lo = N3.frac (76972418975) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (76972418975 : Int) * 274877906944 = (76972418975 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P06LogValue.lo) = q11EdgeS004G019082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G019082P06.l.hi = N3.frac (307889675901) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (307889675901 : Int) * 1099511627776 = (307889675901 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P06LogValue.hi) = q11EdgeS004G019082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G019082P06.a.lo = N3.frac (1050598286513) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1050598286513 : Int) * 1099511627776 = (1050598286513 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G019082P06AtanValue.lo = q11EdgeS004G019082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G019082P06.a.hi = N3.frac (1050598286515) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1050598286515 : Int) * 1099511627776 = (1050598286515 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G019082P06AtanValue.hi = q11EdgeS004G019082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G019082P06_exact : edge (q11EdgeS004G019082X - pinnedEdge 6) q11EdgeS004G019082Y = q11EdgeS004G019082P06 := by
  rw [q11EdgeS004G019082P06U_exact]
  exact q11EdgeS004G019082P06AtU_exact

end Li2Lean.P0.Q11Data
end
