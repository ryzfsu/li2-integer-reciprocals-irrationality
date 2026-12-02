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
def q11EdgeS004G019082P00U : Rat := ((419586648068528506599 : Rat) / 229218770443457005000)
def q11EdgeS004G019082P00LogArgument : Rat := ((206698186053889772741436736520689186546801 : Rat) / 52541244723610238664621815283570025000000)
def q11EdgeS004G019082P00AtanArgument : Rat := ((419586648068528506599 : Rat) / 175057792790000000000)
theorem q11EdgeS004G019082P00U_exact : q11EdgeS004G019082X - pinnedEdge 0 = q11EdgeS004G019082P00U := by
  have hBridge1 : q11EdgeS004G019082X = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((476891340679392757849 : Int) * 32 - (8 : Int) * 229218770443457005000) * (229218770443457005000 : Int) = (419586648068528506599 : Int) * 229218770443457005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G019082X - pinnedEdge 0) = N3.frac (419586648068528506599) (229218770443457005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G019082P00U = N3.frac (419586648068528506599) (229218770443457005000) := rfl
  have hInt9 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (419586648068528506599 : Int) * 229218770443457005000 = (419586648068528506599 : Int) * 229218770443457005000 := rfl
  have hBridge12 : (q11EdgeS004G019082X - pinnedEdge 0) = q11EdgeS004G019082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G019082P00LogArgument_exact : q11EdgeS004G019082P00U ^ 2 + q11EdgeS004G019082Y ^ 2 = q11EdgeS004G019082P00LogArgument := by
  have hBridge1 : q11EdgeS004G019082P00U = N3.frac (419586648068528506599) (229218770443457005000) := rfl
  have hInt2 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (419586648068528506599 : Int) * (419586648068528506599 : Int) * (52541244723610238664621815283570025000000 : Int) = (176052955237383196757336736520689186546801 : Int) * 229218770443457005000 * 229218770443457005000 := rfl
  have hBridge6 : (q11EdgeS004G019082P00U * q11EdgeS004G019082P00U) = N3.frac (176052955237383196757336736520689186546801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P00U ^ 2) = (q11EdgeS004G019082P00U * q11EdgeS004G019082P00U) := pow_two q11EdgeS004G019082P00U
  have hBridge8 : (q11EdgeS004G019082P00U ^ 2) = N3.frac (176052955237383196757336736520689186546801) (52541244723610238664621815283570025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((176052955237383196757336736520689186546801 : Int) * 2101649788944409546584872611342801 + (1225809232660263039364000000000000 : Int) * 52541244723610238664621815283570025000000) * (52541244723610238664621815283570025000000 : Int) = (206698186053889772741436736520689186546801 : Int) * 52541244723610238664621815283570025000000 * 2101649788944409546584872611342801 := rfl
  have hBridge21 : ((q11EdgeS004G019082P00U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = N3.frac (206698186053889772741436736520689186546801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G019082P00LogArgument = N3.frac (206698186053889772741436736520689186546801) (52541244723610238664621815283570025000000) := rfl
  have hInt23 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (206698186053889772741436736520689186546801 : Int) * 52541244723610238664621815283570025000000 = (206698186053889772741436736520689186546801 : Int) * 52541244723610238664621815283570025000000 := rfl
  have hBridge26 : ((q11EdgeS004G019082P00U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = q11EdgeS004G019082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G019082P00AtanArgument_exact : q11EdgeS004G019082P00U / q11EdgeS004G019082Y = q11EdgeS004G019082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G019082P00U = N3.frac (419586648068528506599) (229218770443457005000) := rfl
  have hBridge2 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35011558558000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (419586648068528506599 : Int) * 45843754088691401 * (175057792790000000000 : Int) = (419586648068528506599 : Int) * 229218770443457005000 * (35011558558000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G019082P00U / q11EdgeS004G019082Y) = N3.frac (419586648068528506599) (175057792790000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G019082P00AtanArgument = N3.frac (419586648068528506599) (175057792790000000000) := rfl
  have hInt10 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (419586648068528506599 : Int) * 175057792790000000000 = (419586648068528506599 : Int) * 175057792790000000000 := rfl
  have hBridge13 : (q11EdgeS004G019082P00U / q11EdgeS004G019082Y) = q11EdgeS004G019082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G019082P00LogK : Int := 2
def q11EdgeS004G019082P00LogDown : Rat := ((1081374547757 : Rat) / 1099511627776)
def q11EdgeS004G019082P00LogUp : Rat := ((540687273879 : Rat) / 549755813888)
def q11EdgeS004G019082P00LogY : Rat := ((-18137080019 : Rat) / 2180886175533)
theorem q11EdgeS004G019082P00LogK_exact : logRed q11EdgeS004G019082P00LogArgument = q11EdgeS004G019082P00LogK := by
  have hBridge1 : q11EdgeS004G019082P00LogArgument = N3.frac (206698186053889772741436736520689186546801) (52541244723610238664621815283570025000000) := rfl
  have hInt2 : (52541244723610238664621815283570025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6175293980068719315202414179323596693201 : Int) * 206698186053889772741436736520689186546801 + (-24293715741685297384690565371738987176393 : Int) * 52541244723610238664621815283570025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G019082P00LogArgument.num = (206698186053889772741436736520689186546801 : Int) ∧ q11EdgeS004G019082P00LogArgument.den = (52541244723610238664621815283570025000000 : Nat) := N3.canonical hInt2 (6175293980068719315202414179323596693201) (-24293715741685297384690565371738987176393) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 206698186053889772741436736520689186546801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (206698186053889772741436736520689186546801 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 206698186053889772741436736520689186546801 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 52541244723610238664621815283570025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (52541244723610238664621815283570025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 52541244723610238664621815283570025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (210164978894440954658487261134280100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (206698186053889772741436736520689186546801 : Int) * 1 * (210164978894440954658487261134280100000000 : Int) = (206698186053889772741436736520689186546801 : Int) * 52541244723610238664621815283570025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G019082P00LogArgument / pow2z (2 : Int)) = N3.frac (206698186053889772741436736520689186546801) (210164978894440954658487261134280100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (210164978894440954658487261134280100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210164978894440954658487261134280099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (206698186053889772741436736520689186546801 : Int) * 3 ≤ (4 : Int) * 210164978894440954658487261134280100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220565357416094500409638834975052840359597 rfl
  have hBridge42 : (q11EdgeS004G019082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (210164978894440954658487261134280100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210164978894440954658487261134280099999999 rfl
  have hInt45 : (2 : Int) * 210164978894440954658487261134280100000000 ≤ (206698186053889772741436736520689186546801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199764600372787408907335687293507359640403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G019082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 135 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G019082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G019082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 206698186053889772741436736520689186546801 : Int) - (Nat.log2 52541244723610238664621815283570025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G019082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G019082P00LogDown_exact : rdn (q11EdgeS004G019082P00LogArgument / pow2z q11EdgeS004G019082P00LogK) = q11EdgeS004G019082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G019082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G019082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P00LogArgument = N3.frac (206698186053889772741436736520689186546801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210164978894440954658487261134280100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (206698186053889772741436736520689186546801 : Int) * 1 * (210164978894440954658487261134280100000000 : Int) = (206698186053889772741436736520689186546801 : Int) * 52541244723610238664621815283570025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P00LogArgument / pow2z q11EdgeS004G019082P00LogK) = N3.frac (206698186053889772741436736520689186546801) (210164978894440954658487261134280100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (210164978894440954658487261134280100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1081374547757 : Int) * 210164978894440954658487261134280100000000 ≤ (206698186053889772741436736520689186546801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123308898254815745960488214169752215544576 rfl
  have hInt18 : (206698186053889772741436736520689186546801 : Int) * 1099511627776 < ((1081374547757 : Int)+1) * 210164978894440954658487261134280100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86856080639625208697999046964527884455423 rfl
  have hBridge19 : (rdn (q11EdgeS004G019082P00LogArgument / pow2z q11EdgeS004G019082P00LogK)) = N3.frac (1081374547757) 1099511627776 := root129_rdn_cert (1081374547757 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082P00LogDown = N3.frac (1081374547757) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081374547757 : Int) * 1099511627776 = (1081374547757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G019082P00LogArgument / pow2z q11EdgeS004G019082P00LogK)) = q11EdgeS004G019082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082P00LogUp_exact : rup (q11EdgeS004G019082P00LogArgument / pow2z q11EdgeS004G019082P00LogK) = q11EdgeS004G019082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G019082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G019082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P00LogArgument = N3.frac (206698186053889772741436736520689186546801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210164978894440954658487261134280100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (206698186053889772741436736520689186546801 : Int) * 1 * (210164978894440954658487261134280100000000 : Int) = (206698186053889772741436736520689186546801 : Int) * 52541244723610238664621815283570025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P00LogArgument / pow2z q11EdgeS004G019082P00LogK) = N3.frac (206698186053889772741436736520689186546801) (210164978894440954658487261134280100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (210164978894440954658487261134280100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1081374547758 : Int)-1) * 210164978894440954658487261134280100000000 < (206698186053889772741436736520689186546801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123308898254815745960488214169752215544575 rfl
  have hInt18 : (206698186053889772741436736520689186546801 : Int) * 1099511627776 ≤ (1081374547758 : Int) * 210164978894440954658487261134280100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86856080639625208697999046964527884455424 rfl
  have hBridge19 : (rup (q11EdgeS004G019082P00LogArgument / pow2z q11EdgeS004G019082P00LogK)) = N3.frac (1081374547758) 1099511627776 := root129_rup_cert (1081374547758 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082P00LogUp = N3.frac (540687273879) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081374547758 : Int) * 549755813888 = (540687273879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G019082P00LogArgument / pow2z q11EdgeS004G019082P00LogK)) = q11EdgeS004G019082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082P00LogY_exact : logCoordinate q11EdgeS004G019082P00LogDown = q11EdgeS004G019082P00LogY := by
  have hBridge1 : q11EdgeS004G019082P00LogDown = N3.frac (1081374547757) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1081374547757 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-18137080019 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G019082P00LogDown - (1 : Rat)) = N3.frac (-18137080019) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1081374547757 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2180886175533 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G019082P00LogDown + (1 : Rat)) = N3.frac (2180886175533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-18137080019 : Int) * 1099511627776 * (2180886175533 : Int) = (-18137080019 : Int) * 1099511627776 * (2180886175533 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G019082P00LogDown - (1 : Rat)) / (q11EdgeS004G019082P00LogDown + (1 : Rat))) = N3.frac (-18137080019) (2180886175533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G019082P00LogDown = ((q11EdgeS004G019082P00LogDown - (1 : Rat)) / (q11EdgeS004G019082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G019082P00LogDown = N3.frac (-18137080019) (2180886175533) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G019082P00LogY = N3.frac (-18137080019) (2180886175533) := rfl
  have hInt23 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-18137080019 : Int) * 2180886175533 = (-18137080019 : Int) * 2180886175533 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G019082P00LogDown = q11EdgeS004G019082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G019082P00LogH0 : Rat := ((312377311467920682371792266201780866770752191661456552820902442927160297200038254413757881376616696037496447339562031948460836 : Rat) / 312370109768732792308273381922005597961605946635944382735238292794803282467438407513979691842601954846886042533393947850445955)
def q11EdgeS004G019082P00LogH1 : Rat := ((21892746028703510487004165165167818623024637491065373029430260879656449522181234999730727896437219321 : Rat) / 65675512594082888875291436566008180166446420331818609650412802298655137415793772099375972074106867595)
def q11EdgeS004G019082P00LogH2 : Rat := ((2761779000932178237443321502135405549067140329396220871039672338671012100896 : Rat) / 13808212820647042605409202494049330728805335675203692086938790615429012694355)
def q11EdgeS004G019082P00LogH3 : Rat := ((82951986581956337068644465642852758852928713054605 : Rat) / 580632670440579695046886447747220171193621621804639)
def q11EdgeS004G019082P00LogH4 : Rat := ((1937847044443890690649564 : Rat) / 17439636538980169388724993)
def q11EdgeS004G019082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082P00LogP1 : Rat := ((328953671615609040361 : Rat) / 4756264510630955287834089)
def q11EdgeS004G019082P00LogP2 : Rat := ((108210518069389948834050721036191327010321 : Rat) / 22622052095087520586242329133008578098452790459921)
def q11EdgeS004G019082P00LogP3 : Rat := ((35596247226353029585126951295480916095896406209605849952565881 : Rat) / 107596463537509422899292486966618161523158459806782016261860706094252046969)
def q11EdgeS004G019082P00LogP4 : Rat := ((11709516220845768619467214122391697505556703372140985081735821133649990372040523041 : Rat) / 511757240992853679547725479735128676621660418170015140133086771158351720123068354021111470707326241)
def q11EdgeS004G019082P00LogP5 : Rat := ((3851888353689746355996769113321451663362080176473415800187677902278151958201999513285789265674519457801 : Rat) / 2434052803392723056947584794197446217882643740020345839495363320478986616629390188420620975396898349456254876883589204029449)
def q11EdgeS004G019082P00LogP6 : Rat := ((1267092816599645751856666971707174239180316196045035361696680164901248666864804962120839554441281266584934338257695645306161 : Rat) / 11576998965778594755186533305693881068374985432110999326048760000217843385400284450906765824489559200715700134174655869733270139378448585846582086961)
theorem q11EdgeS004G019082P00LogH6_exact : hsum (q11EdgeS004G019082P00LogY ^ 2) 6 0 = q11EdgeS004G019082P00LogH6 := by
  have hBridge1 : q11EdgeS004G019082P00LogY = N3.frac (-18137080019) (2180886175533) := rfl
  have hInt2 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18137080019 : Int) * (-18137080019 : Int) * (4756264510630955287834089 : Int) = (328953671615609040361 : Int) * 2180886175533 * 2180886175533 := rfl
  have hBridge6 : (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) = N3.frac (328953671615609040361) (4756264510630955287834089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P00LogY ^ 2) = (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) := pow_two q11EdgeS004G019082P00LogY
  have hBridge8 : (q11EdgeS004G019082P00LogY ^ 2) = N3.frac (328953671615609040361) (4756264510630955287834089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G019082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G019082P00LogH5_exact : hsum (q11EdgeS004G019082P00LogY ^ 2) 5 1 = q11EdgeS004G019082P00LogH5 := by
  have hBridge1 : q11EdgeS004G019082P00LogY = N3.frac (-18137080019) (2180886175533) := rfl
  have hInt2 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18137080019 : Int) * (-18137080019 : Int) * (4756264510630955287834089 : Int) = (328953671615609040361 : Int) * 2180886175533 * 2180886175533 := rfl
  have hBridge6 : (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) = N3.frac (328953671615609040361) (4756264510630955287834089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P00LogY ^ 2) = (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) := pow_two q11EdgeS004G019082P00LogY
  have hBridge8 : (q11EdgeS004G019082P00LogY ^ 2) = N3.frac (328953671615609040361) (4756264510630955287834089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (328953671615609040361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4756264510630955287834089 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G019082P00LogY ^ 2) * q11EdgeS004G019082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082P00LogY ^ 2) * q11EdgeS004G019082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082P00LogY ^ 2) * q11EdgeS004G019082P00LogH6)) = q11EdgeS004G019082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P00LogY ^ 2) 5 0 q11EdgeS004G019082P00LogH6 q11EdgeS004G019082P00LogH5 q11EdgeS004G019082P00LogH6_exact hBridge32
theorem q11EdgeS004G019082P00LogH4_exact : hsum (q11EdgeS004G019082P00LogY ^ 2) 4 2 = q11EdgeS004G019082P00LogH4 := by
  have hBridge1 : q11EdgeS004G019082P00LogY = N3.frac (-18137080019) (2180886175533) := rfl
  have hInt2 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18137080019 : Int) * (-18137080019 : Int) * (4756264510630955287834089 : Int) = (328953671615609040361 : Int) * 2180886175533 * 2180886175533 := rfl
  have hBridge6 : (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) = N3.frac (328953671615609040361) (4756264510630955287834089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P00LogY ^ 2) = (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) := pow_two q11EdgeS004G019082P00LogY
  have hBridge8 : (q11EdgeS004G019082P00LogY ^ 2) = N3.frac (328953671615609040361) (4756264510630955287834089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P00LogH4 = N3.frac (1937847044443890690649564) (17439636538980169388724993) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52318909616940508166174979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (328953671615609040361 : Int) * (1 : Int) * (52318909616940508166174979 : Int) = (328953671615609040361 : Int) * 4756264510630955287834089 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G019082P00LogY ^ 2) * q11EdgeS004G019082P00LogH5) = N3.frac (328953671615609040361) (52318909616940508166174979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52318909616940508166174979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17439636538980169388724993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52318909616940508166174979 + (328953671615609040361 : Int) * 9) * (17439636538980169388724993 : Int) = (1937847044443890690649564 : Int) * 9 * 52318909616940508166174979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082P00LogY ^ 2) * q11EdgeS004G019082P00LogH5)) = N3.frac (1937847044443890690649564) (17439636538980169388724993) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17439636538980169388724993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17439636538980169388724993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1937847044443890690649564 : Int) * 17439636538980169388724993 = (1937847044443890690649564 : Int) * 17439636538980169388724993 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082P00LogY ^ 2) * q11EdgeS004G019082P00LogH5)) = q11EdgeS004G019082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P00LogY ^ 2) 4 1 q11EdgeS004G019082P00LogH5 q11EdgeS004G019082P00LogH4 q11EdgeS004G019082P00LogH5_exact hBridge32
theorem q11EdgeS004G019082P00LogH3_exact : hsum (q11EdgeS004G019082P00LogY ^ 2) 3 3 = q11EdgeS004G019082P00LogH3 := by
  have hBridge1 : q11EdgeS004G019082P00LogY = N3.frac (-18137080019) (2180886175533) := rfl
  have hInt2 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18137080019 : Int) * (-18137080019 : Int) * (4756264510630955287834089 : Int) = (328953671615609040361 : Int) * 2180886175533 * 2180886175533 := rfl
  have hBridge6 : (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) = N3.frac (328953671615609040361) (4756264510630955287834089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P00LogY ^ 2) = (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) := pow_two q11EdgeS004G019082P00LogY
  have hBridge8 : (q11EdgeS004G019082P00LogY ^ 2) = N3.frac (328953671615609040361) (4756264510630955287834089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P00LogH3 = N3.frac (82951986581956337068644465642852758852928713054605) (580632670440579695046886447747220171193621621804639) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P00LogH4 = N3.frac (1937847044443890690649564) (17439636538980169388724993) := rfl
  have hInt19 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17439636538980169388724993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82947524348654242149555206821031453027660231686377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (328953671615609040361 : Int) * (1937847044443890690649564 : Int) * (82947524348654242149555206821031453027660231686377 : Int) = (637461900299274155608403117329403609783052604 : Int) * 4756264510630955287834089 * 17439636538980169388724993 := rfl
  have hBridge23 : ((q11EdgeS004G019082P00LogY ^ 2) * q11EdgeS004G019082P00LogH4) = N3.frac (637461900299274155608403117329403609783052604) (82947524348654242149555206821031453027660231686377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82947524348654242149555206821031453027660231686377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (580632670440579695046886447747220171193621621804639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82947524348654242149555206821031453027660231686377 + (637461900299274155608403117329403609783052604 : Int) * 7) * (580632670440579695046886447747220171193621621804639 : Int) = (82951986581956337068644465642852758852928713054605 : Int) * 7 * 82947524348654242149555206821031453027660231686377 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082P00LogY ^ 2) * q11EdgeS004G019082P00LogH4)) = N3.frac (82951986581956337068644465642852758852928713054605) (580632670440579695046886447747220171193621621804639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (580632670440579695046886447747220171193621621804639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (580632670440579695046886447747220171193621621804639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (82951986581956337068644465642852758852928713054605 : Int) * 580632670440579695046886447747220171193621621804639 = (82951986581956337068644465642852758852928713054605 : Int) * 580632670440579695046886447747220171193621621804639 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082P00LogY ^ 2) * q11EdgeS004G019082P00LogH4)) = q11EdgeS004G019082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P00LogY ^ 2) 3 2 q11EdgeS004G019082P00LogH4 q11EdgeS004G019082P00LogH3 q11EdgeS004G019082P00LogH4_exact hBridge32
theorem q11EdgeS004G019082P00LogH2_exact : hsum (q11EdgeS004G019082P00LogY ^ 2) 2 4 = q11EdgeS004G019082P00LogH2 := by
  have hBridge1 : q11EdgeS004G019082P00LogY = N3.frac (-18137080019) (2180886175533) := rfl
  have hInt2 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18137080019 : Int) * (-18137080019 : Int) * (4756264510630955287834089 : Int) = (328953671615609040361 : Int) * 2180886175533 * 2180886175533 := rfl
  have hBridge6 : (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) = N3.frac (328953671615609040361) (4756264510630955287834089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P00LogY ^ 2) = (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) := pow_two q11EdgeS004G019082P00LogY
  have hBridge8 : (q11EdgeS004G019082P00LogY ^ 2) = N3.frac (328953671615609040361) (4756264510630955287834089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P00LogH2 = N3.frac (2761779000932178237443321502135405549067140329396220871039672338671012100896) (13808212820647042605409202494049330728805335675203692086938790615429012694355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P00LogH3 = N3.frac (82951986581956337068644465642852758852928713054605) (580632670440579695046886447747220171193621621804639) := rfl
  have hInt19 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (580632670440579695046886447747220171193621621804639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2761642564129408521081840498809866145761067135040738417387758123085802538871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (328953671615609040361 : Int) * (82951986581956337068644465642852758852928713054605 : Int) * (2761642564129408521081840498809866145761067135040738417387758123085802538871 : Int) = (27287360553943272296200665107880661214638871096490730382843117041912405 : Int) * 4756264510630955287834089 * 580632670440579695046886447747220171193621621804639 := rfl
  have hBridge23 : ((q11EdgeS004G019082P00LogY ^ 2) * q11EdgeS004G019082P00LogH3) = N3.frac (27287360553943272296200665107880661214638871096490730382843117041912405) (2761642564129408521081840498809866145761067135040738417387758123085802538871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2761642564129408521081840498809866145761067135040738417387758123085802538871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13808212820647042605409202494049330728805335675203692086938790615429012694355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2761642564129408521081840498809866145761067135040738417387758123085802538871 + (27287360553943272296200665107880661214638871096490730382843117041912405 : Int) * 5) * (13808212820647042605409202494049330728805335675203692086938790615429012694355 : Int) = (2761779000932178237443321502135405549067140329396220871039672338671012100896 : Int) * 5 * 2761642564129408521081840498809866145761067135040738417387758123085802538871 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082P00LogY ^ 2) * q11EdgeS004G019082P00LogH3)) = N3.frac (2761779000932178237443321502135405549067140329396220871039672338671012100896) (13808212820647042605409202494049330728805335675203692086938790615429012694355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13808212820647042605409202494049330728805335675203692086938790615429012694355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13808212820647042605409202494049330728805335675203692086938790615429012694355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2761779000932178237443321502135405549067140329396220871039672338671012100896 : Int) * 13808212820647042605409202494049330728805335675203692086938790615429012694355 = (2761779000932178237443321502135405549067140329396220871039672338671012100896 : Int) * 13808212820647042605409202494049330728805335675203692086938790615429012694355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082P00LogY ^ 2) * q11EdgeS004G019082P00LogH3)) = q11EdgeS004G019082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P00LogY ^ 2) 2 3 q11EdgeS004G019082P00LogH3 q11EdgeS004G019082P00LogH2 q11EdgeS004G019082P00LogH3_exact hBridge32
theorem q11EdgeS004G019082P00LogH1_exact : hsum (q11EdgeS004G019082P00LogY ^ 2) 1 5 = q11EdgeS004G019082P00LogH1 := by
  have hBridge1 : q11EdgeS004G019082P00LogY = N3.frac (-18137080019) (2180886175533) := rfl
  have hInt2 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18137080019 : Int) * (-18137080019 : Int) * (4756264510630955287834089 : Int) = (328953671615609040361 : Int) * 2180886175533 * 2180886175533 := rfl
  have hBridge6 : (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) = N3.frac (328953671615609040361) (4756264510630955287834089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P00LogY ^ 2) = (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) := pow_two q11EdgeS004G019082P00LogY
  have hBridge8 : (q11EdgeS004G019082P00LogY ^ 2) = N3.frac (328953671615609040361) (4756264510630955287834089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P00LogH1 = N3.frac (21892746028703510487004165165167818623024637491065373029430260879656449522181234999730727896437219321) (65675512594082888875291436566008180166446420331818609650412802298655137415793772099375972074106867595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P00LogH2 = N3.frac (2761779000932178237443321502135405549067140329396220871039672338671012100896) (13808212820647042605409202494049330728805335675203692086938790615429012694355) := rfl
  have hInt19 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13808212820647042605409202494049330728805335675203692086938790615429012694355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65675512594082888875291436566008180166446420331818609650412802298655137415793772099375972074106867595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (328953671615609040361 : Int) * (2761779000932178237443321502135405549067140329396220871039672338671012100896 : Int) * (65675512594082888875291436566008180166446420331818609650412802298655137415793772099375972074106867595 : Int) = (908497342547528573686309831758567542497380459169812625993446771403716916644299938737205068263456 : Int) * 4756264510630955287834089 * 13808212820647042605409202494049330728805335675203692086938790615429012694355 := rfl
  have hBridge23 : ((q11EdgeS004G019082P00LogY ^ 2) * q11EdgeS004G019082P00LogH2) = N3.frac (908497342547528573686309831758567542497380459169812625993446771403716916644299938737205068263456) (65675512594082888875291436566008180166446420331818609650412802298655137415793772099375972074106867595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65675512594082888875291436566008180166446420331818609650412802298655137415793772099375972074106867595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65675512594082888875291436566008180166446420331818609650412802298655137415793772099375972074106867595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65675512594082888875291436566008180166446420331818609650412802298655137415793772099375972074106867595 + (908497342547528573686309831758567542497380459169812625993446771403716916644299938737205068263456 : Int) * 3) * (65675512594082888875291436566008180166446420331818609650412802298655137415793772099375972074106867595 : Int) = (21892746028703510487004165165167818623024637491065373029430260879656449522181234999730727896437219321 : Int) * 3 * 65675512594082888875291436566008180166446420331818609650412802298655137415793772099375972074106867595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082P00LogY ^ 2) * q11EdgeS004G019082P00LogH2)) = N3.frac (21892746028703510487004165165167818623024637491065373029430260879656449522181234999730727896437219321) (65675512594082888875291436566008180166446420331818609650412802298655137415793772099375972074106867595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65675512594082888875291436566008180166446420331818609650412802298655137415793772099375972074106867595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65675512594082888875291436566008180166446420331818609650412802298655137415793772099375972074106867595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21892746028703510487004165165167818623024637491065373029430260879656449522181234999730727896437219321 : Int) * 65675512594082888875291436566008180166446420331818609650412802298655137415793772099375972074106867595 = (21892746028703510487004165165167818623024637491065373029430260879656449522181234999730727896437219321 : Int) * 65675512594082888875291436566008180166446420331818609650412802298655137415793772099375972074106867595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082P00LogY ^ 2) * q11EdgeS004G019082P00LogH2)) = q11EdgeS004G019082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P00LogY ^ 2) 1 4 q11EdgeS004G019082P00LogH2 q11EdgeS004G019082P00LogH1 q11EdgeS004G019082P00LogH2_exact hBridge32
theorem q11EdgeS004G019082P00LogH0_exact : hsum (q11EdgeS004G019082P00LogY ^ 2) 0 6 = q11EdgeS004G019082P00LogH0 := by
  have hBridge1 : q11EdgeS004G019082P00LogY = N3.frac (-18137080019) (2180886175533) := rfl
  have hInt2 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-18137080019 : Int) * (-18137080019 : Int) * (4756264510630955287834089 : Int) = (328953671615609040361 : Int) * 2180886175533 * 2180886175533 := rfl
  have hBridge6 : (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) = N3.frac (328953671615609040361) (4756264510630955287834089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P00LogY ^ 2) = (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) := pow_two q11EdgeS004G019082P00LogY
  have hBridge8 : (q11EdgeS004G019082P00LogY ^ 2) = N3.frac (328953671615609040361) (4756264510630955287834089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082P00LogH0 = N3.frac (312377311467920682371792266201780866770752191661456552820902442927160297200038254413757881376616696037496447339562031948460836) (312370109768732792308273381922005597961605946635944382735238292794803282467438407513979691842601954846886042533393947850445955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082P00LogH1 = N3.frac (21892746028703510487004165165167818623024637491065373029430260879656449522181234999730727896437219321) (65675512594082888875291436566008180166446420331818609650412802298655137415793772099375972074106867595) := rfl
  have hInt19 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65675512594082888875291436566008180166446420331818609650412802298655137415793772099375972074106867595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (312370109768732792308273381922005597961605946635944382735238292794803282467438407513979691842601954846886042533393947850445955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (328953671615609040361 : Int) * (21892746028703510487004165165167818623024637491065373029430260879656449522181234999730727896437219321 : Int) * (312370109768732792308273381922005597961605946635944382735238292794803282467438407513979691842601954846886042533393947850445955 : Int) = (7201699187890063518884279775268809146245025512170085664150132357014732599846899778189534014741190610404806168084098014881 : Int) * 4756264510630955287834089 * 65675512594082888875291436566008180166446420331818609650412802298655137415793772099375972074106867595 := rfl
  have hBridge23 : ((q11EdgeS004G019082P00LogY ^ 2) * q11EdgeS004G019082P00LogH1) = N3.frac (7201699187890063518884279775268809146245025512170085664150132357014732599846899778189534014741190610404806168084098014881) (312370109768732792308273381922005597961605946635944382735238292794803282467438407513979691842601954846886042533393947850445955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (312370109768732792308273381922005597961605946635944382735238292794803282467438407513979691842601954846886042533393947850445955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (312370109768732792308273381922005597961605946635944382735238292794803282467438407513979691842601954846886042533393947850445955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 312370109768732792308273381922005597961605946635944382735238292794803282467438407513979691842601954846886042533393947850445955 + (7201699187890063518884279775268809146245025512170085664150132357014732599846899778189534014741190610404806168084098014881 : Int) * 1) * (312370109768732792308273381922005597961605946635944382735238292794803282467438407513979691842601954846886042533393947850445955 : Int) = (312377311467920682371792266201780866770752191661456552820902442927160297200038254413757881376616696037496447339562031948460836 : Int) * 1 * 312370109768732792308273381922005597961605946635944382735238292794803282467438407513979691842601954846886042533393947850445955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082P00LogY ^ 2) * q11EdgeS004G019082P00LogH1)) = N3.frac (312377311467920682371792266201780866770752191661456552820902442927160297200038254413757881376616696037496447339562031948460836) (312370109768732792308273381922005597961605946635944382735238292794803282467438407513979691842601954846886042533393947850445955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (312370109768732792308273381922005597961605946635944382735238292794803282467438407513979691842601954846886042533393947850445955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (312370109768732792308273381922005597961605946635944382735238292794803282467438407513979691842601954846886042533393947850445955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (312377311467920682371792266201780866770752191661456552820902442927160297200038254413757881376616696037496447339562031948460836 : Int) * 312370109768732792308273381922005597961605946635944382735238292794803282467438407513979691842601954846886042533393947850445955 = (312377311467920682371792266201780866770752191661456552820902442927160297200038254413757881376616696037496447339562031948460836 : Int) * 312370109768732792308273381922005597961605946635944382735238292794803282467438407513979691842601954846886042533393947850445955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082P00LogY ^ 2) * q11EdgeS004G019082P00LogH1)) = q11EdgeS004G019082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082P00LogY ^ 2) 0 5 q11EdgeS004G019082P00LogH1 q11EdgeS004G019082P00LogH0 q11EdgeS004G019082P00LogH1_exact hBridge32
theorem q11EdgeS004G019082P00LogP0_exact : (q11EdgeS004G019082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G019082P00LogP0 := by
  have hBridge1 : q11EdgeS004G019082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G019082P00LogP1_exact : (q11EdgeS004G019082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G019082P00LogP1 := by
  have hBridge1 : q11EdgeS004G019082P00LogP1 = N3.frac (328953671615609040361) (4756264510630955287834089) := rfl
  have hBridge2 : q11EdgeS004G019082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082P00LogY = N3.frac (-18137080019) (2180886175533) := rfl
  have hInt4 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18137080019 : Int) * (-18137080019 : Int) * (4756264510630955287834089 : Int) = (328953671615609040361 : Int) * 2180886175533 * 2180886175533 := rfl
  have hBridge8 : (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) = N3.frac (328953671615609040361) (4756264510630955287834089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P00LogY ^ 2) = (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) := pow_two q11EdgeS004G019082P00LogY
  have hBridge10 : (q11EdgeS004G019082P00LogY ^ 2) = N3.frac (328953671615609040361) (4756264510630955287834089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (328953671615609040361 : Int) * (4756264510630955287834089 : Int) = (328953671615609040361 : Int) * 1 * 4756264510630955287834089 := rfl
  have hBridge15 : (q11EdgeS004G019082P00LogP0 * (q11EdgeS004G019082P00LogY ^ 2)) = N3.frac (328953671615609040361) (4756264510630955287834089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (328953671615609040361 : Int) * 4756264510630955287834089 = (328953671615609040361 : Int) * 4756264510630955287834089 := rfl
  have hBridge19 : (q11EdgeS004G019082P00LogP0 * (q11EdgeS004G019082P00LogY ^ 2)) = q11EdgeS004G019082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P00LogY ^ 2) 0 q11EdgeS004G019082P00LogP0 q11EdgeS004G019082P00LogP1 q11EdgeS004G019082P00LogP0_exact hBridge19
theorem q11EdgeS004G019082P00LogP2_exact : (q11EdgeS004G019082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G019082P00LogP2 := by
  have hBridge1 : q11EdgeS004G019082P00LogP2 = N3.frac (108210518069389948834050721036191327010321) (22622052095087520586242329133008578098452790459921) := rfl
  have hBridge2 : q11EdgeS004G019082P00LogP1 = N3.frac (328953671615609040361) (4756264510630955287834089) := rfl
  have hBridge3 : q11EdgeS004G019082P00LogY = N3.frac (-18137080019) (2180886175533) := rfl
  have hInt4 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18137080019 : Int) * (-18137080019 : Int) * (4756264510630955287834089 : Int) = (328953671615609040361 : Int) * 2180886175533 * 2180886175533 := rfl
  have hBridge8 : (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) = N3.frac (328953671615609040361) (4756264510630955287834089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P00LogY ^ 2) = (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) := pow_two q11EdgeS004G019082P00LogY
  have hBridge10 : (q11EdgeS004G019082P00LogY ^ 2) = N3.frac (328953671615609040361) (4756264510630955287834089) := hBridge9.trans hBridge8
  have hInt11 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22622052095087520586242329133008578098452790459921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (328953671615609040361 : Int) * (328953671615609040361 : Int) * (22622052095087520586242329133008578098452790459921 : Int) = (108210518069389948834050721036191327010321 : Int) * 4756264510630955287834089 * 4756264510630955287834089 := rfl
  have hBridge15 : (q11EdgeS004G019082P00LogP1 * (q11EdgeS004G019082P00LogY ^ 2)) = N3.frac (108210518069389948834050721036191327010321) (22622052095087520586242329133008578098452790459921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22622052095087520586242329133008578098452790459921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22622052095087520586242329133008578098452790459921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108210518069389948834050721036191327010321 : Int) * 22622052095087520586242329133008578098452790459921 = (108210518069389948834050721036191327010321 : Int) * 22622052095087520586242329133008578098452790459921 := rfl
  have hBridge19 : (q11EdgeS004G019082P00LogP1 * (q11EdgeS004G019082P00LogY ^ 2)) = q11EdgeS004G019082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P00LogY ^ 2) 1 q11EdgeS004G019082P00LogP1 q11EdgeS004G019082P00LogP2 q11EdgeS004G019082P00LogP1_exact hBridge19
theorem q11EdgeS004G019082P00LogP3_exact : (q11EdgeS004G019082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G019082P00LogP3 := by
  have hBridge1 : q11EdgeS004G019082P00LogP3 = N3.frac (35596247226353029585126951295480916095896406209605849952565881) (107596463537509422899292486966618161523158459806782016261860706094252046969) := rfl
  have hBridge2 : q11EdgeS004G019082P00LogP2 = N3.frac (108210518069389948834050721036191327010321) (22622052095087520586242329133008578098452790459921) := rfl
  have hBridge3 : q11EdgeS004G019082P00LogY = N3.frac (-18137080019) (2180886175533) := rfl
  have hInt4 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18137080019 : Int) * (-18137080019 : Int) * (4756264510630955287834089 : Int) = (328953671615609040361 : Int) * 2180886175533 * 2180886175533 := rfl
  have hBridge8 : (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) = N3.frac (328953671615609040361) (4756264510630955287834089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P00LogY ^ 2) = (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) := pow_two q11EdgeS004G019082P00LogY
  have hBridge10 : (q11EdgeS004G019082P00LogY ^ 2) = N3.frac (328953671615609040361) (4756264510630955287834089) := hBridge9.trans hBridge8
  have hInt11 : (22622052095087520586242329133008578098452790459921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107596463537509422899292486966618161523158459806782016261860706094252046969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108210518069389948834050721036191327010321 : Int) * (328953671615609040361 : Int) * (107596463537509422899292486966618161523158459806782016261860706094252046969 : Int) = (35596247226353029585126951295480916095896406209605849952565881 : Int) * 22622052095087520586242329133008578098452790459921 * 4756264510630955287834089 := rfl
  have hBridge15 : (q11EdgeS004G019082P00LogP2 * (q11EdgeS004G019082P00LogY ^ 2)) = N3.frac (35596247226353029585126951295480916095896406209605849952565881) (107596463537509422899292486966618161523158459806782016261860706094252046969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107596463537509422899292486966618161523158459806782016261860706094252046969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107596463537509422899292486966618161523158459806782016261860706094252046969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35596247226353029585126951295480916095896406209605849952565881 : Int) * 107596463537509422899292486966618161523158459806782016261860706094252046969 = (35596247226353029585126951295480916095896406209605849952565881 : Int) * 107596463537509422899292486966618161523158459806782016261860706094252046969 := rfl
  have hBridge19 : (q11EdgeS004G019082P00LogP2 * (q11EdgeS004G019082P00LogY ^ 2)) = q11EdgeS004G019082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P00LogY ^ 2) 2 q11EdgeS004G019082P00LogP2 q11EdgeS004G019082P00LogP3 q11EdgeS004G019082P00LogP2_exact hBridge19
theorem q11EdgeS004G019082P00LogP4_exact : (q11EdgeS004G019082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G019082P00LogP4 := by
  have hBridge1 : q11EdgeS004G019082P00LogP4 = N3.frac (11709516220845768619467214122391697505556703372140985081735821133649990372040523041) (511757240992853679547725479735128676621660418170015140133086771158351720123068354021111470707326241) := rfl
  have hBridge2 : q11EdgeS004G019082P00LogP3 = N3.frac (35596247226353029585126951295480916095896406209605849952565881) (107596463537509422899292486966618161523158459806782016261860706094252046969) := rfl
  have hBridge3 : q11EdgeS004G019082P00LogY = N3.frac (-18137080019) (2180886175533) := rfl
  have hInt4 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18137080019 : Int) * (-18137080019 : Int) * (4756264510630955287834089 : Int) = (328953671615609040361 : Int) * 2180886175533 * 2180886175533 := rfl
  have hBridge8 : (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) = N3.frac (328953671615609040361) (4756264510630955287834089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P00LogY ^ 2) = (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) := pow_two q11EdgeS004G019082P00LogY
  have hBridge10 : (q11EdgeS004G019082P00LogY ^ 2) = N3.frac (328953671615609040361) (4756264510630955287834089) := hBridge9.trans hBridge8
  have hInt11 : (107596463537509422899292486966618161523158459806782016261860706094252046969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (511757240992853679547725479735128676621660418170015140133086771158351720123068354021111470707326241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35596247226353029585126951295480916095896406209605849952565881 : Int) * (328953671615609040361 : Int) * (511757240992853679547725479735128676621660418170015140133086771158351720123068354021111470707326241 : Int) = (11709516220845768619467214122391697505556703372140985081735821133649990372040523041 : Int) * 107596463537509422899292486966618161523158459806782016261860706094252046969 * 4756264510630955287834089 := rfl
  have hBridge15 : (q11EdgeS004G019082P00LogP3 * (q11EdgeS004G019082P00LogY ^ 2)) = N3.frac (11709516220845768619467214122391697505556703372140985081735821133649990372040523041) (511757240992853679547725479735128676621660418170015140133086771158351720123068354021111470707326241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (511757240992853679547725479735128676621660418170015140133086771158351720123068354021111470707326241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (511757240992853679547725479735128676621660418170015140133086771158351720123068354021111470707326241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11709516220845768619467214122391697505556703372140985081735821133649990372040523041 : Int) * 511757240992853679547725479735128676621660418170015140133086771158351720123068354021111470707326241 = (11709516220845768619467214122391697505556703372140985081735821133649990372040523041 : Int) * 511757240992853679547725479735128676621660418170015140133086771158351720123068354021111470707326241 := rfl
  have hBridge19 : (q11EdgeS004G019082P00LogP3 * (q11EdgeS004G019082P00LogY ^ 2)) = q11EdgeS004G019082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P00LogY ^ 2) 3 q11EdgeS004G019082P00LogP3 q11EdgeS004G019082P00LogP4 q11EdgeS004G019082P00LogP3_exact hBridge19
theorem q11EdgeS004G019082P00LogP5_exact : (q11EdgeS004G019082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G019082P00LogP5 := by
  have hBridge1 : q11EdgeS004G019082P00LogP5 = N3.frac (3851888353689746355996769113321451663362080176473415800187677902278151958201999513285789265674519457801) (2434052803392723056947584794197446217882643740020345839495363320478986616629390188420620975396898349456254876883589204029449) := rfl
  have hBridge2 : q11EdgeS004G019082P00LogP4 = N3.frac (11709516220845768619467214122391697505556703372140985081735821133649990372040523041) (511757240992853679547725479735128676621660418170015140133086771158351720123068354021111470707326241) := rfl
  have hBridge3 : q11EdgeS004G019082P00LogY = N3.frac (-18137080019) (2180886175533) := rfl
  have hInt4 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18137080019 : Int) * (-18137080019 : Int) * (4756264510630955287834089 : Int) = (328953671615609040361 : Int) * 2180886175533 * 2180886175533 := rfl
  have hBridge8 : (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) = N3.frac (328953671615609040361) (4756264510630955287834089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P00LogY ^ 2) = (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) := pow_two q11EdgeS004G019082P00LogY
  have hBridge10 : (q11EdgeS004G019082P00LogY ^ 2) = N3.frac (328953671615609040361) (4756264510630955287834089) := hBridge9.trans hBridge8
  have hInt11 : (511757240992853679547725479735128676621660418170015140133086771158351720123068354021111470707326241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2434052803392723056947584794197446217882643740020345839495363320478986616629390188420620975396898349456254876883589204029449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11709516220845768619467214122391697505556703372140985081735821133649990372040523041 : Int) * (328953671615609040361 : Int) * (2434052803392723056947584794197446217882643740020345839495363320478986616629390188420620975396898349456254876883589204029449 : Int) = (3851888353689746355996769113321451663362080176473415800187677902278151958201999513285789265674519457801 : Int) * 511757240992853679547725479735128676621660418170015140133086771158351720123068354021111470707326241 * 4756264510630955287834089 := rfl
  have hBridge15 : (q11EdgeS004G019082P00LogP4 * (q11EdgeS004G019082P00LogY ^ 2)) = N3.frac (3851888353689746355996769113321451663362080176473415800187677902278151958201999513285789265674519457801) (2434052803392723056947584794197446217882643740020345839495363320478986616629390188420620975396898349456254876883589204029449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2434052803392723056947584794197446217882643740020345839495363320478986616629390188420620975396898349456254876883589204029449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2434052803392723056947584794197446217882643740020345839495363320478986616629390188420620975396898349456254876883589204029449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3851888353689746355996769113321451663362080176473415800187677902278151958201999513285789265674519457801 : Int) * 2434052803392723056947584794197446217882643740020345839495363320478986616629390188420620975396898349456254876883589204029449 = (3851888353689746355996769113321451663362080176473415800187677902278151958201999513285789265674519457801 : Int) * 2434052803392723056947584794197446217882643740020345839495363320478986616629390188420620975396898349456254876883589204029449 := rfl
  have hBridge19 : (q11EdgeS004G019082P00LogP4 * (q11EdgeS004G019082P00LogY ^ 2)) = q11EdgeS004G019082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P00LogY ^ 2) 4 q11EdgeS004G019082P00LogP4 q11EdgeS004G019082P00LogP5 q11EdgeS004G019082P00LogP4_exact hBridge19
theorem q11EdgeS004G019082P00LogP6_exact : (q11EdgeS004G019082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G019082P00LogP6 := by
  have hBridge1 : q11EdgeS004G019082P00LogP6 = N3.frac (1267092816599645751856666971707174239180316196045035361696680164901248666864804962120839554441281266584934338257695645306161) (11576998965778594755186533305693881068374985432110999326048760000217843385400284450906765824489559200715700134174655869733270139378448585846582086961) := rfl
  have hBridge2 : q11EdgeS004G019082P00LogP5 = N3.frac (3851888353689746355996769113321451663362080176473415800187677902278151958201999513285789265674519457801) (2434052803392723056947584794197446217882643740020345839495363320478986616629390188420620975396898349456254876883589204029449) := rfl
  have hBridge3 : q11EdgeS004G019082P00LogY = N3.frac (-18137080019) (2180886175533) := rfl
  have hInt4 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-18137080019 : Int) * (-18137080019 : Int) * (4756264510630955287834089 : Int) = (328953671615609040361 : Int) * 2180886175533 * 2180886175533 := rfl
  have hBridge8 : (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) = N3.frac (328953671615609040361) (4756264510630955287834089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P00LogY ^ 2) = (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) := pow_two q11EdgeS004G019082P00LogY
  have hBridge10 : (q11EdgeS004G019082P00LogY ^ 2) = N3.frac (328953671615609040361) (4756264510630955287834089) := hBridge9.trans hBridge8
  have hInt11 : (2434052803392723056947584794197446217882643740020345839495363320478986616629390188420620975396898349456254876883589204029449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11576998965778594755186533305693881068374985432110999326048760000217843385400284450906765824489559200715700134174655869733270139378448585846582086961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3851888353689746355996769113321451663362080176473415800187677902278151958201999513285789265674519457801 : Int) * (328953671615609040361 : Int) * (11576998965778594755186533305693881068374985432110999326048760000217843385400284450906765824489559200715700134174655869733270139378448585846582086961 : Int) = (1267092816599645751856666971707174239180316196045035361696680164901248666864804962120839554441281266584934338257695645306161 : Int) * 2434052803392723056947584794197446217882643740020345839495363320478986616629390188420620975396898349456254876883589204029449 * 4756264510630955287834089 := rfl
  have hBridge15 : (q11EdgeS004G019082P00LogP5 * (q11EdgeS004G019082P00LogY ^ 2)) = N3.frac (1267092816599645751856666971707174239180316196045035361696680164901248666864804962120839554441281266584934338257695645306161) (11576998965778594755186533305693881068374985432110999326048760000217843385400284450906765824489559200715700134174655869733270139378448585846582086961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11576998965778594755186533305693881068374985432110999326048760000217843385400284450906765824489559200715700134174655869733270139378448585846582086961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11576998965778594755186533305693881068374985432110999326048760000217843385400284450906765824489559200715700134174655869733270139378448585846582086961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1267092816599645751856666971707174239180316196045035361696680164901248666864804962120839554441281266584934338257695645306161 : Int) * 11576998965778594755186533305693881068374985432110999326048760000217843385400284450906765824489559200715700134174655869733270139378448585846582086961 = (1267092816599645751856666971707174239180316196045035361696680164901248666864804962120839554441281266584934338257695645306161 : Int) * 11576998965778594755186533305693881068374985432110999326048760000217843385400284450906765824489559200715700134174655869733270139378448585846582086961 := rfl
  have hBridge19 : (q11EdgeS004G019082P00LogP5 * (q11EdgeS004G019082P00LogY ^ 2)) = q11EdgeS004G019082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P00LogY ^ 2) 5 q11EdgeS004G019082P00LogP5 q11EdgeS004G019082P00LogP6 q11EdgeS004G019082P00LogP5_exact hBridge19
def q11EdgeS004G019082P00LogPositive : QI := ⟨((1505958433059 : Rat) / 1099511627776), ((1505958433061 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G019082P00LogPositive_exact : logPos q11EdgeS004G019082P00LogArgument q11EdgeS004G019082P00LogK = q11EdgeS004G019082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G019082P00LogArgument q11EdgeS004G019082P00LogK q11EdgeS004G019082P00LogDown q11EdgeS004G019082P00LogUp q11EdgeS004G019082P00LogY q11EdgeS004G019082P00LogH0 q11EdgeS004G019082P00LogP6 q11EdgeS004G019082P00LogPositive
    q11EdgeS004G019082P00LogDown_exact q11EdgeS004G019082P00LogUp_exact q11EdgeS004G019082P00LogY_exact q11EdgeS004G019082P00LogH0_exact q11EdgeS004G019082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P00LogDown = N3.frac (1081374547757) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G019082P00LogUp = N3.frac (540687273879) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G019082P00LogY = N3.frac (-18137080019) (2180886175533) := rfl
  have hBridge7 : q11EdgeS004G019082P00LogH0 = N3.frac (312377311467920682371792266201780866770752191661456552820902442927160297200038254413757881376616696037496447339562031948460836) (312370109768732792308273381922005597961605946635944382735238292794803282467438407513979691842601954846886042533393947850445955) := rfl
  have hBridge8 : q11EdgeS004G019082P00LogP6 = N3.frac (1267092816599645751856666971707174239180316196045035361696680164901248666864804962120839554441281266584934338257695645306161) (11576998965778594755186533305693881068374985432110999326048760000217843385400284450906765824489559200715700134174655869733270139378448585846582086961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1081374547757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1081374547756 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G019082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2180886175533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2180886175532 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-18137080019 : Int) * 1 < (0 : Int) * 2180886175533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18137080018 rfl
  have hBridge16 : q11EdgeS004G019082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G019082P00LogY) = N3.frac (18137080019) (2180886175533) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-18137080019) (2180886175533))
  have hInt18 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (312370109768732792308273381922005597961605946635944382735238292794803282467438407513979691842601954846886042533393947850445955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (681243654044355062520994335054506649431503573529654831933148234084670600637486460166399100375242055105654853894931097366007525048459819015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-18137080019 : Int) * (312377311467920682371792266201780866770752191661456552820902442927160297200038254413757881376616696037496447339562031948460836 : Int) * (681243654044355062520994335054506649431503573529654831933148234084670600637486460166399100375242055105654853894931097366007525048459819015 : Int) = (-5665612294213763767722279040547048780924310628983462056604607783162486898756915470163406629019606891523473289825856237863468666419635884 : Int) * 2180886175533 * 312370109768732792308273381922005597961605946635944382735238292794803282467438407513979691842601954846886042533393947850445955 := rfl
  have hBridge22 : (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogH0) = N3.frac (-5665612294213763767722279040547048780924310628983462056604607783162486898756915470163406629019606891523473289825856237863468666419635884) (681243654044355062520994335054506649431503573529654831933148234084670600637486460166399100375242055105654853894931097366007525048459819015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (681243654044355062520994335054506649431503573529654831933148234084670600637486460166399100375242055105654853894931097366007525048459819015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (681243654044355062520994335054506649431503573529654831933148234084670600637486460166399100375242055105654853894931097366007525048459819015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5665612294213763767722279040547048780924310628983462056604607783162486898756915470163406629019606891523473289825856237863468666419635884 : Int) * (681243654044355062520994335054506649431503573529654831933148234084670600637486460166399100375242055105654853894931097366007525048459819015 : Int) = (-11331224588427527535444558081094097561848621257966924113209215566324973797513830940326813258039213783046946579651712475726937332839271768 : Int) * 1 * 681243654044355062520994335054506649431503573529654831933148234084670600637486460166399100375242055105654853894931097366007525048459819015 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogH0)) = N3.frac (-11331224588427527535444558081094097561848621257966924113209215566324973797513830940326813258039213783046946579651712475726937332839271768) (681243654044355062520994335054506649431503573529654831933148234084670600637486460166399100375242055105654853894931097366007525048459819015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11576998965778594755186533305693881068374985432110999326048760000217843385400284450906765824489559200715700134174655869733270139378448585846582086961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25248116998626375861273811037079256256048074054161146730929220701152080707650787724468383412925062277137855582048620193198981363078614598109824640712120916525213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18137080019 : Int) * (1267092816599645751856666971707174239180316196045035361696680164901248666864804962120839554441281266584934338257695645306161 : Int) * (25248116998626375861273811037079256256048074054161146730929220701152080707650787724468383412925062277137855582048620193198981363078614598109824640712120916525213 : Int) = (22981363806167866488477786684487428212388839817390497682777295757464062303944041452813930946361825168936624952840638961465683810697059 : Int) * 2180886175533 * 11576998965778594755186533305693881068374985432110999326048760000217843385400284450906765824489559200715700134174655869733270139378448585846582086961 := rfl
  have hBridge32 : ((-q11EdgeS004G019082P00LogY) * q11EdgeS004G019082P00LogP6) = N3.frac (22981363806167866488477786684487428212388839817390497682777295757464062303944041452813930946361825168936624952840638961465683810697059) (25248116998626375861273811037079256256048074054161146730929220701152080707650787724468383412925062277137855582048620193198981363078614598109824640712120916525213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2180886175533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-18137080019 : Int) * (-18137080019 : Int) * (4756264510630955287834089 : Int) = (328953671615609040361 : Int) * 2180886175533 * 2180886175533 := rfl
  have hBridge37 : (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) = N3.frac (328953671615609040361) (4756264510630955287834089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G019082P00LogY ^ 2) = (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogY) := pow_two q11EdgeS004G019082P00LogY
  have hBridge39 : (q11EdgeS004G019082P00LogY ^ 2) = N3.frac (328953671615609040361) (4756264510630955287834089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4756264510630955287834089 - (328953671615609040361 : Int) * 1) * (4756264510630955287834089 : Int) = (4755935556959339678793728 : Int) * 1 * 4756264510630955287834089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G019082P00LogY ^ 2)) = N3.frac (4755935556959339678793728) (4756264510630955287834089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25248116998626375861273811037079256256048074054161146730929220701152080707650787724468383412925062277137855582048620193198981363078614598109824640712120916525213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4756264510630955287834089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25246370783551601385844496890863769876093974116722338784860940985690902121870559916902431999136706164248768366981650936852165673712770287530827496245082797899776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4755935556959339678793728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (22981363806167866488477786684487428212388839817390497682777295757464062303944041452813930946361825168936624952840638961465683810697059 : Int) * 4756264510630955287834089 * (25246370783551601385844496890863769876093974116722338784860940985690902121870559916902431999136706164248768366981650936852165673712770287530827496245082797899776 : Int) = (22981363806167866488477786684487428212388839817390497682777295757464062303944041452813930946361825168936624952840638961465683810697059 : Int) * 25248116998626375861273811037079256256048074054161146730929220701152080707650787724468383412925062277137855582048620193198981363078614598109824640712120916525213 * (4755935556959339678793728 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G019082P00LogY) * q11EdgeS004G019082P00LogP6) / ((1 : Rat) - (q11EdgeS004G019082P00LogY ^ 2))) = N3.frac (22981363806167866488477786684487428212388839817390497682777295757464062303944041452813930946361825168936624952840638961465683810697059) (25246370783551601385844496890863769876093974116722338784860940985690902121870559916902431999136706164248768366981650936852165673712770287530827496245082797899776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25246370783551601385844496890863769876093974116722338784860940985690902121870559916902431999136706164248768366981650936852165673712770287530827496245082797899776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12623185391775800692922248445431884938046987058361169392430470492845451060935279958451215999568353082124384183490825468426082836856385143765413748122541398949888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (22981363806167866488477786684487428212388839817390497682777295757464062303944041452813930946361825168936624952840638961465683810697059 : Int) * (12623185391775800692922248445431884938046987058361169392430470492845451060935279958451215999568353082124384183490825468426082836856385143765413748122541398949888 : Int) = (22981363806167866488477786684487428212388839817390497682777295757464062303944041452813930946361825168936624952840638961465683810697059 : Int) * 1 * 25246370783551601385844496890863769876093974116722338784860940985690902121870559916902431999136706164248768366981650936852165673712770287530827496245082797899776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G019082P00LogY) * q11EdgeS004G019082P00LogP6) / ((1 : Rat) - (q11EdgeS004G019082P00LogY ^ 2)))) = N3.frac (22981363806167866488477786684487428212388839817390497682777295757464062303944041452813930946361825168936624952840638961465683810697059) (12623185391775800692922248445431884938046987058361169392430470492845451060935279958451215999568353082124384183490825468426082836856385143765413748122541398949888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G019082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G019082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G019082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G019082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((540687273879 : Int) * 1099511627776 - (1081374547757 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G019082P00LogUp - q11EdgeS004G019082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081374547757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1081374547757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1081374547757 : Int) = (1 : Int) * 1099511627776 * (1081374547757 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G019082P00LogUp - q11EdgeS004G019082P00LogDown) / q11EdgeS004G019082P00LogDown) = N3.frac (1) (1081374547757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (681243654044355062520994335054506649431503573529654831933148234084670600637486460166399100375242055105654853894931097366007525048459819015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12623185391775800692922248445431884938046987058361169392430470492845451060935279958451215999568353082124384183490825468426082836856385143765413748122541398949888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (694275196547669038110723664498753671592584288209864316583675877106499808351440397714816879976259419516841130091995400763434556027101182907097756146739776942243840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11331224588427527535444558081094097561848621257966924113209215566324973797513830940326813258039213783046946579651712475726937332839271768 : Int) * 12623185391775800692922248445431884938046987058361169392430470492845451060935279958451215999568353082124384183490825468426082836856385143765413748122541398949888 - (22981363806167866488477786684487428212388839817390497682777295757464062303944041452813930946361825168936624952840638961465683810697059 : Int) * 681243654044355062520994335054506649431503573529654831933148234084670600637486460166399100375242055105654853894931097366007525048459819015) * (694275196547669038110723664498753671592584288209864316583675877106499808351440397714816879976259419516841130091995400763434556027101182907097756146739776942243840 : Int) = (-11547980126570236648283890064024038729550774274053433346929638241246280160389762244929813091510609557654158694282602220142189339004448767233181307824208203882053 : Int) * 681243654044355062520994335054506649431503573529654831933148234084670600637486460166399100375242055105654853894931097366007525048459819015 * 12623185391775800692922248445431884938046987058361169392430470492845451060935279958451215999568353082124384183490825468426082836856385143765413748122541398949888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P00LogY) * q11EdgeS004G019082P00LogP6) / ((1 : Rat) - (q11EdgeS004G019082P00LogY ^ 2))))) = N3.frac (-11547980126570236648283890064024038729550774274053433346929638241246280160389762244929813091510609557654158694282602220142189339004448767233181307824208203882053) (694275196547669038110723664498753671592584288209864316583675877106499808351440397714816879976259419516841130091995400763434556027101182907097756146739776942243840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G019082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (694275196547669038110723664498753671592584288209864316583675877106499808351440397714816879976259419516841130091995400763434556027101182907097756146739776942243840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (66211242346541312991211286973834387931116513081537658365600192747735958895820655604821861264825765563663590439986743999808745959005468645772719969438531584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11547980126570236648283890064024038729550774274053433346929638241246280160389762244929813091510609557654158694282602220142189339004448767233181307824208203882053 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 694275196547669038110723664498753671592584288209864316583675877106499808351440397714816879976259419516841130091995400763434556027101182907097756146739776942243840) * (66211242346541312991211286973834387931116513081537658365600192747735958895820655604821861264825765563663590439986743999808745959005468645772719969438531584000000000000000000000 : Int) = (90686970702444753793154090978543306167184685516113738054935937673722723985058666484992475929688273695279969169570325228475137579089592860665820141603432294932733940902231049931 : Int) * 694275196547669038110723664498753671592584288209864316583675877106499808351440397714816879976259419516841130091995400763434556027101182907097756146739776942243840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P00LogY) * q11EdgeS004G019082P00LogP6) / ((1 : Rat) - (q11EdgeS004G019082P00LogY ^ 2))))) + ((q11EdgeS004G019082P00LogK : Rat) * L2.lo)) = N3.frac (90686970702444753793154090978543306167184685516113738054935937673722723985058666484992475929688273695279969169570325228475137579089592860665820141603432294932733940902231049931) (66211242346541312991211286973834387931116513081537658365600192747735958895820655604821861264825765563663590439986743999808745959005468645772719969438531584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (681243654044355062520994335054506649431503573529654831933148234084670600637486460166399100375242055105654853894931097366007525048459819015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12623185391775800692922248445431884938046987058361169392430470492845451060935279958451215999568353082124384183490825468426082836856385143765413748122541398949888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (99182170935381291158674809214107667370369184029980616654810839586642829764491485387830982853751345645263018584570771537633508003871597558156822306677110991749120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11331224588427527535444558081094097561848621257966924113209215566324973797513830940326813258039213783046946579651712475726937332839271768 : Int) * 12623185391775800692922248445431884938046987058361169392430470492845451060935279958451215999568353082124384183490825468426082836856385143765413748122541398949888 + (22981363806167866488477786684487428212388839817390497682777295757464062303944041452813930946361825168936624952840638961465683810697059 : Int) * 681243654044355062520994335054506649431503573529654831933148234084670600637486460166399100375242055105654853894931097366007525048459819015) * (99182170935381291158674809214107667370369184029980616654810839586642829764491485387830982853751345645263018584570771537633508003871597558156822306677110991749120 : Int) = (-1649711446652890949754841076582002864440780077356699721901790696924842892490716734203897110066250874829942697821456874334488679425100564966127935228427003886509 : Int) * 681243654044355062520994335054506649431503573529654831933148234084670600637486460166399100375242055105654853894931097366007525048459819015 * 12623185391775800692922248445431884938046987058361169392430470492845451060935279958451215999568353082124384183490825468426082836856385143765413748122541398949888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P00LogY) * q11EdgeS004G019082P00LogP6) / ((1 : Rat) - (q11EdgeS004G019082P00LogY ^ 2))))) = N3.frac (-1649711446652890949754841076582002864440780077356699721901790696924842892490716734203897110066250874829942697821456874334488679425100564966127935228427003886509) (99182170935381291158674809214107667370369184029980616654810839586642829764491485387830982853751345645263018584570771537633508003871597558156822306677110991749120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (99182170935381291158674809214107667370369184029980616654810839586642829764491485387830982853751345645263018584570771537633508003871597558156822306677110991749120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1081374547757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (694275196547669038110723664498753671592584288209864316583675877106499808351440397714816879976259419516841130091995400763434556027101182907097756146739776942243840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1649711446652890949754841076582002864440780077356699721901790696924842892490716734203897110066250874829942697821456874334488679425100564966127935228427003886509 : Int) * 1081374547757 + (1 : Int) * 99182170935381291158674809214107667370369184029980616654810839586642829764491485387830982853751345645263018584570771537633508003871597558156822306677110991749120) * (694275196547669038110723664498753671592584288209864316583675877106499808351440397714816879976259419516841130091995400763434556027101182907097756146739776942243840 : Int) = (-11547980125928206374880705501362678852648441675381713814043890572702837802002957661556684603804283844946132252390858068854176917798337486263212276124492164096443 : Int) * 99182170935381291158674809214107667370369184029980616654810839586642829764491485387830982853751345645263018584570771537633508003871597558156822306677110991749120 * 1081374547757 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P00LogY) * q11EdgeS004G019082P00LogP6) / ((1 : Rat) - (q11EdgeS004G019082P00LogY ^ 2))))) + ((q11EdgeS004G019082P00LogUp - q11EdgeS004G019082P00LogDown) / q11EdgeS004G019082P00LogDown)) = N3.frac (-11547980125928206374880705501362678852648441675381713814043890572702837802002957661556684603804283844946132252390858068854176917798337486263212276124492164096443) (694275196547669038110723664498753671592584288209864316583675877106499808351440397714816879976259419516841130091995400763434556027101182907097756146739776942243840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G019082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (694275196547669038110723664498753671592584288209864316583675877106499808351440397714816879976259419516841130091995400763434556027101182907097756146739776942243840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (66211242346541312991211286973834387931116513081537658365600192747735958895820655604821861264825765563663590439986743999808745959005468645772719969438531584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11547980125928206374880705501362678852648441675381713814043890572702837802002957661556684603804283844946132252390858068854176917798337486263212276124492164096443 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 694275196547669038110723664498753671592584288209864316583675877106499808351440397714816879976259419516841130091995400763434556027101182907097756146739776942243840) * (66211242346541312991211286973834387931116513081537658365600192747735958895820655604821861264825765563663590439986743999808745959005468645772719969438531584000000000000000000000 : Int) = (90686970702505982571496503446095176318048693459044839556026074797303959011566440488744815112008792809596686336646842618756976442594966060366827807595589125300757385296674519349 : Int) * 694275196547669038110723664498753671592584288209864316583675877106499808351440397714816879976259419516841130091995400763434556027101182907097756146739776942243840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P00LogY) * q11EdgeS004G019082P00LogP6) / ((1 : Rat) - (q11EdgeS004G019082P00LogY ^ 2))))) + ((q11EdgeS004G019082P00LogUp - q11EdgeS004G019082P00LogDown) / q11EdgeS004G019082P00LogDown)) + ((q11EdgeS004G019082P00LogK : Rat) * L2.hi)) = N3.frac (90686970702505982571496503446095176318048693459044839556026074797303959011566440488744815112008792809596686336646842618756976442594966060366827807595589125300757385296674519349) (66211242346541312991211286973834387931116513081537658365600192747735958895820655604821861264825765563663590439986743999808745959005468645772719969438531584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (66211242346541312991211286973834387931116513081537658365600192747735958895820655604821861264825765563663590439986743999808745959005468645772719969438531584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1505958433059 : Int) * 66211242346541312991211286973834387931116513081537658365600192747735958895820655604821861264825765563663590439986743999808745959005468645772719969438531584000000000000000000000 ≤ (90686970702444753793154090978543306167184685516113738054935937673722723985058666484992475929688273695279969169570325228475137579089592860665820141603432294932733940902231049931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32391405369375007501334471475408298408539311779359724586934701873705551246357369359154994051778943268993887783068365822672374571944177636387269011576376331335447779683342483456 rfl
  have hInt115 : (90686970702444753793154090978543306167184685516113738054935937673722723985058666484992475929688273695279969169570325228475137579089592860665820141603432294932733940902231049931 : Int) * 1099511627776 < ((1505958433059 : Int)+1) * 66211242346541312991211286973834387931116513081537658365600192747735958895820655604821861264825765563663590439986743999808745959005468645772719969438531584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33819836977166305489876815498426089522577201302177933778665490874030407649463286245666867213046822294669702656918378177136371387061291009385450957862155252664552220316657516543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P00LogY) * q11EdgeS004G019082P00LogP6) / ((1 : Rat) - (q11EdgeS004G019082P00LogY ^ 2))))) + ((q11EdgeS004G019082P00LogK : Rat) * L2.lo))) = N3.frac (1505958433059) 1099511627776 := root129_rdn_cert (1505958433059 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (66211242346541312991211286973834387931116513081537658365600192747735958895820655604821861264825765563663590439986743999808745959005468645772719969438531584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1505958433061 : Int)-1) * 66211242346541312991211286973834387931116513081537658365600192747735958895820655604821861264825765563663590439986743999808745959005468645772719969438531584000000000000000000000 < (90686970702505982571496503446095176318048693459044839556026074797303959011566440488744815112008792809596686336646842618756976442594966060366827807595589125300757385296674519349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33501916764835521806876715791045976620991522778115773469184707689958695934607900075231945134648696086235288277037754046194396738559164333105423649160011233200209449081397837823 rfl
  have hInt119 : (90686970702505982571496503446095176318048693459044839556026074797303959011566440488744815112008792809596686336646842618756976442594966060366827807595589125300757385296674519349 : Int) * 1099511627776 ≤ (1505958433061 : Int) * 66211242346541312991211286973834387931116513081537658365600192747735958895820655604821861264825765563663590439986743999808745959005468645772719969438531584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32709325581705791184334571182788411310124990303421884896415485057777262961212755529589916130177069477428302162948989953614349220446304312667296320278520350799790550918602162176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P00LogY) * q11EdgeS004G019082P00LogP6) / ((1 : Rat) - (q11EdgeS004G019082P00LogY ^ 2))))) + ((q11EdgeS004G019082P00LogUp - q11EdgeS004G019082P00LogDown) / q11EdgeS004G019082P00LogDown)) + ((q11EdgeS004G019082P00LogK : Rat) * L2.hi))) = N3.frac (1505958433061) 1099511627776 := root129_rup_cert (1505958433061 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G019082P00LogPositive.lo = N3.frac (1505958433059) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G019082P00LogPositive.hi = N3.frac (1505958433061) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1505958433059 : Int) * 1099511627776 = (1505958433059 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082P00LogY) * q11EdgeS004G019082P00LogP6) / ((1 : Rat) - (q11EdgeS004G019082P00LogY ^ 2))))) + ((q11EdgeS004G019082P00LogK : Rat) * L2.lo))) = q11EdgeS004G019082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1505958433061 : Int) * 1099511627776 = (1505958433061 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G019082P00LogY * q11EdgeS004G019082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082P00LogY) * q11EdgeS004G019082P00LogP6) / ((1 : Rat) - (q11EdgeS004G019082P00LogY ^ 2))))) + ((q11EdgeS004G019082P00LogUp - q11EdgeS004G019082P00LogDown) / q11EdgeS004G019082P00LogDown)) + ((q11EdgeS004G019082P00LogK : Rat) * L2.hi))) = q11EdgeS004G019082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G019082P00LogValue : QI := ⟨((1505958433059 : Rat) / 1099511627776), ((1505958433061 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G019082P00LogValue_exact : logI q11EdgeS004G019082P00LogArgument = q11EdgeS004G019082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G019082P00LogArgument q11EdgeS004G019082P00LogK q11EdgeS004G019082P00LogPositive q11EdgeS004G019082P00LogValue q11EdgeS004G019082P00LogK_exact q11EdgeS004G019082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P00LogArgument = N3.frac (206698186053889772741436736520689186546801) (52541244723610238664621815283570025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (52541244723610238664621815283570025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52541244723610238664621815283570024999999 rfl
  have hInt7 : (0 : Int) * 52541244723610238664621815283570025000000 < (206698186053889772741436736520689186546801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206698186053889772741436736520689186546800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G019082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082P00LogPositive.lo = N3.frac (1505958433059) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G019082P00LogPositive.hi = N3.frac (1505958433061) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G019082P00LogValue.lo = N3.frac (1505958433059) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G019082P00LogValue.hi = N3.frac (1505958433061) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1505958433059 : Int) * 1099511627776 = (1505958433059 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G019082P00LogPositive.lo = q11EdgeS004G019082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1505958433061 : Int) * 1099511627776 = (1505958433061 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G019082P00LogPositive.hi = q11EdgeS004G019082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G019082P00AtanMagnitude : Rat := ((419586648068528506599 : Rat) / 175057792790000000000)
def q11EdgeS004G019082P00AtanReduced : Rat := ((175057792790000000000 : Rat) / 419586648068528506599)
def q11EdgeS004G019082P00AtanRatio : Rat := ((-69471062488528506599 : Rat) / 1014231088927057013198)
def q11EdgeS004G019082P00AtanDown : Rat := ((-75312462647 : Rat) / 1099511627776)
def q11EdgeS004G019082P00AtanUp : Rat := ((-37656231323 : Rat) / 549755813888)
def q11EdgeS004G019082P00AtanIndex : Nat := 2
theorem q11EdgeS004G019082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G019082P00AtanArgument = q11EdgeS004G019082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G019082P00AtanArgument = N3.frac (419586648068528506599) (175057792790000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (0 : Int) * 175057792790000000000 ≤ (419586648068528506599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419586648068528506599 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G019082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G019082P00AtanMagnitude = N3.frac (419586648068528506599) (175057792790000000000) := rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (419586648068528506599 : Int) * 175057792790000000000 = (419586648068528506599 : Int) * 175057792790000000000 := rfl
  have hBridge11 : q11EdgeS004G019082P00AtanArgument = q11EdgeS004G019082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G019082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G019082P00AtanMagnitude = q11EdgeS004G019082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G019082P00AtanMagnitude = N3.frac (419586648068528506599) (175057792790000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (1 : Int) * 175057792790000000000 < (419586648068528506599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244528855278528506598 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G019082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (419586648068528506599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (419586648068528506599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175057792790000000000 * (419586648068528506599 : Int) = (175057792790000000000 : Int) * 1 * (419586648068528506599 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G019082P00AtanMagnitude) = N3.frac (175057792790000000000) (419586648068528506599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G019082P00AtanReduced = N3.frac (175057792790000000000) (419586648068528506599) := rfl
  have hInt14 : (419586648068528506599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (419586648068528506599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175057792790000000000 : Int) * 419586648068528506599 = (175057792790000000000 : Int) * 419586648068528506599 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G019082P00AtanMagnitude) = q11EdgeS004G019082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G019082P00AtanIndex_exact : atIdx q11EdgeS004G019082P00AtanReduced = q11EdgeS004G019082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G019082P00AtanReduced = N3.frac (175057792790000000000) (419586648068528506599) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (419586648068528506599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 419586648068528506598 rfl
  have hInt12 : (1 : Int) * 419586648068528506599 ≤ (175057792790000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 980875694251471493401 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (419586648068528506599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 419586648068528506598 rfl
  have hInt24 : (3 : Int) * 419586648068528506599 ≤ (175057792790000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141702398114414480203 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (419586648068528506599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 419586648068528506598 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (175057792790000000000 : Int) * 8 < (5 : Int) * 419586648068528506599 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697470898022642532994 rfl
  have hBridge37 : q11EdgeS004G019082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G019082P00AtanIndex]
theorem q11EdgeS004G019082P00AtanRatio_exact : (q11EdgeS004G019082P00AtanReduced - (q11EdgeS004G019082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G019082P00AtanReduced * ((q11EdgeS004G019082P00AtanIndex : Rat) / 4)) = q11EdgeS004G019082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G019082P00AtanReduced = N3.frac (175057792790000000000) (419586648068528506599) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G019082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G019082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G019082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G019082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (419586648068528506599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (839173296137057013198 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175057792790000000000 : Int) * 2 - (1 : Int) * 419586648068528506599) * (839173296137057013198 : Int) = (-69471062488528506599 : Int) * 419586648068528506599 * 2 := rfl
  have hBridge16 : (q11EdgeS004G019082P00AtanReduced - ((q11EdgeS004G019082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-69471062488528506599) (839173296137057013198) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (419586648068528506599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (419586648068528506599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175057792790000000000 : Int) * (1 : Int) * (419586648068528506599 : Int) = (87528896395000000000 : Int) * 419586648068528506599 * 2 := rfl
  have hBridge22 : (q11EdgeS004G019082P00AtanReduced * ((q11EdgeS004G019082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (87528896395000000000) (419586648068528506599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (419586648068528506599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (419586648068528506599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 419586648068528506599 + (87528896395000000000 : Int) * 1) * (419586648068528506599 : Int) = (507115544463528506599 : Int) * 1 * 419586648068528506599 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G019082P00AtanReduced * ((q11EdgeS004G019082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (507115544463528506599) (419586648068528506599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (839173296137057013198 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (419586648068528506599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1014231088927057013198 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (507115544463528506599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-69471062488528506599 : Int) * 419586648068528506599 * (1014231088927057013198 : Int) = (-69471062488528506599 : Int) * 839173296137057013198 * (507115544463528506599 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082P00AtanReduced - ((q11EdgeS004G019082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082P00AtanReduced * ((q11EdgeS004G019082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-69471062488528506599) (1014231088927057013198) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G019082P00AtanRatio = N3.frac (-69471062488528506599) (1014231088927057013198) := rfl
  have hInt35 : (1014231088927057013198 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1014231088927057013198 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-69471062488528506599 : Int) * 1014231088927057013198 = (-69471062488528506599 : Int) * 1014231088927057013198 := rfl
  have hBridge38 : ((q11EdgeS004G019082P00AtanReduced - ((q11EdgeS004G019082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082P00AtanReduced * ((q11EdgeS004G019082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G019082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G019082P00AtanDown_exact : rdn q11EdgeS004G019082P00AtanRatio = q11EdgeS004G019082P00AtanDown := by
  have hBridge1 : q11EdgeS004G019082P00AtanRatio = N3.frac (-69471062488528506599) (1014231088927057013198) := rfl
  have hInt2 : 0 < (1014231088927057013198 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-75312462647 : Int) * 1014231088927057013198 ≤ (-69471062488528506599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154924996468913321282 rfl
  have hInt4 : (-69471062488528506599 : Int) * 1099511627776 < ((-75312462647 : Int)+1) * 1014231088927057013198 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 859306092458143691915 rfl
  have hBridge5 : (rdn q11EdgeS004G019082P00AtanRatio) = N3.frac (-75312462647) 1099511627776 := root129_rdn_cert (-75312462647 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082P00AtanDown = N3.frac (-75312462647) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-75312462647 : Int) * 1099511627776 = (-75312462647 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G019082P00AtanRatio) = q11EdgeS004G019082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G019082P00AtanUp_exact : rup q11EdgeS004G019082P00AtanRatio = q11EdgeS004G019082P00AtanUp := by
  have hBridge1 : q11EdgeS004G019082P00AtanRatio = N3.frac (-69471062488528506599) (1014231088927057013198) := rfl
  have hInt2 : 0 < (1014231088927057013198 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-75312462646 : Int)-1) * 1014231088927057013198 < (-69471062488528506599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154924996468913321281 rfl
  have hInt4 : (-69471062488528506599 : Int) * 1099511627776 ≤ (-75312462646 : Int) * 1014231088927057013198 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 859306092458143691916 rfl
  have hBridge5 : (rup q11EdgeS004G019082P00AtanRatio) = N3.frac (-75312462646) 1099511627776 := root129_rup_cert (-75312462646 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082P00AtanUp = N3.frac (-37656231323) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-75312462646 : Int) * 549755813888 = (-37656231323 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G019082P00AtanRatio) = q11EdgeS004G019082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G019082P00AtanH0 : Rat := ((8933541975784685667779264323977254420359613731024574668539192684868982619382767865430510712102862867964093008556826146340373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G019082P00AtanH1 : Rat := ((2460143317610470473898370793181732587644457133821249671766686927095743566700778635346085079648947963 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G019082P00AtanH2 : Rat := ((1220336585460484676708039622988823275282409701965298519928858066810089914613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G019082P00AtanH3 : Rat := ((144162700852918924555880945344542100700234987180959 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G019082P00AtanH4 : Rat := ((13247136312491318989548455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G019082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082P00AtanP1 : Rat := ((5671967029955770246609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G019082P00AtanP2 : Rat := ((32171209988905281494044390873625028675998881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G019082P00AtanP3 : Rat := ((182474042370854497742989569945095039789522959284348696252778044529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G019082P00AtanP4 : Rat := ((1034986752150238962231124474961342381124955665468910267134562337795047140161823113252161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G019082P00AtanP5 : Rat := ((5870410734637159791585796153525592111610278316975895002976231957960360651880258189347636020119723054972172049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G019082P00AtanP6 : Rat := ((33296776139160402531619426479651475997592745508707388203762221174310363713839132126881204894383231696194313364398908163905106831841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G019082P00AtanH6_exact : hsum (-q11EdgeS004G019082P00AtanDown ^ 2) 6 0 = q11EdgeS004G019082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G019082P00AtanDown = N3.frac (-75312462647) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-75312462647 : Int) * (-75312462647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5671967029955770246609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P00AtanDown ^ 2) = (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) := pow_two q11EdgeS004G019082P00AtanDown
  have hBridge8 : (q11EdgeS004G019082P00AtanDown ^ 2) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P00AtanDown ^ 2)) = N3.frac (-5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G019082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G019082P00AtanH5_exact : hsum (-q11EdgeS004G019082P00AtanDown ^ 2) 5 1 = q11EdgeS004G019082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G019082P00AtanDown = N3.frac (-75312462647) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-75312462647 : Int) * (-75312462647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5671967029955770246609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P00AtanDown ^ 2) = (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) := pow_two q11EdgeS004G019082P00AtanDown
  have hBridge8 : (q11EdgeS004G019082P00AtanDown ^ 2) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P00AtanDown ^ 2)) = N3.frac (-5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5671967029955770246609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P00AtanDown ^ 2)) * q11EdgeS004G019082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082P00AtanDown ^ 2)) * q11EdgeS004G019082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082P00AtanDown ^ 2)) * q11EdgeS004G019082P00AtanH6)) = q11EdgeS004G019082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P00AtanDown ^ 2) 5 0 q11EdgeS004G019082P00AtanH6 q11EdgeS004G019082P00AtanH5 q11EdgeS004G019082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a76b14555d040078 : q11EdgeS004G019082P00AtanH4 = N3.frac (13247136312491318989548455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G019082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P00AtanH4_exact : hsum (-q11EdgeS004G019082P00AtanDown ^ 2) 4 2 = q11EdgeS004G019082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G019082P00AtanDown = N3.frac (-75312462647) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-75312462647 : Int) * (-75312462647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5671967029955770246609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P00AtanDown ^ 2) = (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) := pow_two q11EdgeS004G019082P00AtanDown
  have hBridge8 : (q11EdgeS004G019082P00AtanDown ^ 2) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P00AtanDown ^ 2)) = N3.frac (-5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P00AtanH4 = N3.frac (13247136312491318989548455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a76b14555d040078
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5671967029955770246609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5671967029955770246609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P00AtanDown ^ 2)) * q11EdgeS004G019082P00AtanH5) = N3.frac (-5671967029955770246609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5671967029955770246609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13247136312491318989548455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082P00AtanDown ^ 2)) * q11EdgeS004G019082P00AtanH5)) = N3.frac (13247136312491318989548455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13247136312491318989548455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13247136312491318989548455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082P00AtanDown ^ 2)) * q11EdgeS004G019082P00AtanH5)) = q11EdgeS004G019082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P00AtanDown ^ 2) 4 1 q11EdgeS004G019082P00AtanH5 q11EdgeS004G019082P00AtanH4 q11EdgeS004G019082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8c082fa9ed3fe9d0 : q11EdgeS004G019082P00AtanH3 = N3.frac (144162700852918924555880945344542100700234987180959) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G019082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P00AtanH3_exact : hsum (-q11EdgeS004G019082P00AtanDown ^ 2) 3 3 = q11EdgeS004G019082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G019082P00AtanDown = N3.frac (-75312462647) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-75312462647 : Int) * (-75312462647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5671967029955770246609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P00AtanDown ^ 2) = (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) := pow_two q11EdgeS004G019082P00AtanDown
  have hBridge8 : (q11EdgeS004G019082P00AtanDown ^ 2) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P00AtanDown ^ 2)) = N3.frac (-5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P00AtanH3 = N3.frac (144162700852918924555880945344542100700234987180959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c082fa9ed3fe9d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P00AtanH4 = N3.frac (13247136312491318989548455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a76b14555d040078
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5671967029955770246609 : Int) * (13247136312491318989548455 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-75137320405780620897693299195702606528904939095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P00AtanDown ^ 2)) * q11EdgeS004G019082P00AtanH4) = N3.frac (-75137320405780620897693299195702606528904939095) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-75137320405780620897693299195702606528904939095 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144162700852918924555880945344542100700234987180959 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082P00AtanDown ^ 2)) * q11EdgeS004G019082P00AtanH4)) = N3.frac (144162700852918924555880945344542100700234987180959) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144162700852918924555880945344542100700234987180959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144162700852918924555880945344542100700234987180959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082P00AtanDown ^ 2)) * q11EdgeS004G019082P00AtanH4)) = q11EdgeS004G019082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P00AtanDown ^ 2) 3 2 q11EdgeS004G019082P00AtanH4 q11EdgeS004G019082P00AtanH3 q11EdgeS004G019082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4ef65d0420e55c8a : q11EdgeS004G019082P00AtanH2 = N3.frac (1220336585460484676708039622988823275282409701965298519928858066810089914613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G019082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P00AtanH2_exact : hsum (-q11EdgeS004G019082P00AtanDown ^ 2) 2 4 = q11EdgeS004G019082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G019082P00AtanDown = N3.frac (-75312462647) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-75312462647 : Int) * (-75312462647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5671967029955770246609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P00AtanDown ^ 2) = (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) := pow_two q11EdgeS004G019082P00AtanDown
  have hBridge8 : (q11EdgeS004G019082P00AtanDown ^ 2) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P00AtanDown ^ 2)) = N3.frac (-5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P00AtanH2 = N3.frac (1220336585460484676708039622988823275282409701965298519928858066810089914613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4ef65d0420e55c8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P00AtanH3 = N3.frac (144162700852918924555880945344542100700234987180959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c082fa9ed3fe9d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5671967029955770246609 : Int) * (144162700852918924555880945344542100700234987180959 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-817686086187132738637109005203851237207327713901083609883006137139118031 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P00AtanDown ^ 2)) * q11EdgeS004G019082P00AtanH3) = N3.frac (-817686086187132738637109005203851237207327713901083609883006137139118031) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-817686086187132738637109005203851237207327713901083609883006137139118031 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220336585460484676708039622988823275282409701965298519928858066810089914613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082P00AtanDown ^ 2)) * q11EdgeS004G019082P00AtanH3)) = N3.frac (1220336585460484676708039622988823275282409701965298519928858066810089914613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220336585460484676708039622988823275282409701965298519928858066810089914613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220336585460484676708039622988823275282409701965298519928858066810089914613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082P00AtanDown ^ 2)) * q11EdgeS004G019082P00AtanH3)) = q11EdgeS004G019082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P00AtanDown ^ 2) 2 3 q11EdgeS004G019082P00AtanH3 q11EdgeS004G019082P00AtanH2 q11EdgeS004G019082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c9a6ddc7399f318b : q11EdgeS004G019082P00AtanH1 = N3.frac (2460143317610470473898370793181732587644457133821249671766686927095743566700778635346085079648947963) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G019082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P00AtanH1_exact : hsum (-q11EdgeS004G019082P00AtanDown ^ 2) 1 5 = q11EdgeS004G019082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G019082P00AtanDown = N3.frac (-75312462647) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-75312462647 : Int) * (-75312462647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5671967029955770246609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P00AtanDown ^ 2) = (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) := pow_two q11EdgeS004G019082P00AtanDown
  have hBridge8 : (q11EdgeS004G019082P00AtanDown ^ 2) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P00AtanDown ^ 2)) = N3.frac (-5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P00AtanH1 = N3.frac (2460143317610470473898370793181732587644457133821249671766686927095743566700778635346085079648947963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c9a6ddc7399f318b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P00AtanH2 = N3.frac (1220336585460484676708039622988823275282409701965298519928858066810089914613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4ef65d0420e55c8a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5671967029955770246609 : Int) * (1220336585460484676708039622988823275282409701965298519928858066810089914613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6921708878180671267879277444100104721666589500684277522146129938920216575861199930436130762797317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P00AtanDown ^ 2)) * q11EdgeS004G019082P00AtanH2) = N3.frac (-6921708878180671267879277444100104721666589500684277522146129938920216575861199930436130762797317) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6921708878180671267879277444100104721666589500684277522146129938920216575861199930436130762797317 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2460143317610470473898370793181732587644457133821249671766686927095743566700778635346085079648947963 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082P00AtanDown ^ 2)) * q11EdgeS004G019082P00AtanH2)) = N3.frac (2460143317610470473898370793181732587644457133821249671766686927095743566700778635346085079648947963) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2460143317610470473898370793181732587644457133821249671766686927095743566700778635346085079648947963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2460143317610470473898370793181732587644457133821249671766686927095743566700778635346085079648947963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082P00AtanDown ^ 2)) * q11EdgeS004G019082P00AtanH2)) = q11EdgeS004G019082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P00AtanDown ^ 2) 1 4 q11EdgeS004G019082P00AtanH2 q11EdgeS004G019082P00AtanH1 q11EdgeS004G019082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0a34448bbe7721f8 : q11EdgeS004G019082P00AtanH0 = N3.frac (8933541975784685667779264323977254420359613731024574668539192684868982619382767865430510712102862867964093008556826146340373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G019082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P00AtanH0_exact : hsum (-q11EdgeS004G019082P00AtanDown ^ 2) 0 6 = q11EdgeS004G019082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G019082P00AtanDown = N3.frac (-75312462647) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-75312462647 : Int) * (-75312462647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5671967029955770246609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082P00AtanDown ^ 2) = (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) := pow_two q11EdgeS004G019082P00AtanDown
  have hBridge8 : (q11EdgeS004G019082P00AtanDown ^ 2) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082P00AtanDown ^ 2)) = N3.frac (-5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082P00AtanH0 = N3.frac (8933541975784685667779264323977254420359613731024574668539192684868982619382767865430510712102862867964093008556826146340373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a34448bbe7721f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082P00AtanH1 = N3.frac (2460143317610470473898370793181732587644457133821249671766686927095743566700778635346085079648947963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c9a6ddc7399f318b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5671967029955770246609 : Int) * (2460143317610470473898370793181732587644457133821249671766686927095743566700778635346085079648947963 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-13953851786452595378495607013181724192816841128684803419041985544361390905586873961210437012814717961311482328743918207467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082P00AtanDown ^ 2)) * q11EdgeS004G019082P00AtanH1) = N3.frac (-13953851786452595378495607013181724192816841128684803419041985544361390905586873961210437012814717961311482328743918207467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-13953851786452595378495607013181724192816841128684803419041985544361390905586873961210437012814717961311482328743918207467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8933541975784685667779264323977254420359613731024574668539192684868982619382767865430510712102862867964093008556826146340373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082P00AtanDown ^ 2)) * q11EdgeS004G019082P00AtanH1)) = N3.frac (8933541975784685667779264323977254420359613731024574668539192684868982619382767865430510712102862867964093008556826146340373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8933541975784685667779264323977254420359613731024574668539192684868982619382767865430510712102862867964093008556826146340373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8933541975784685667779264323977254420359613731024574668539192684868982619382767865430510712102862867964093008556826146340373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082P00AtanDown ^ 2)) * q11EdgeS004G019082P00AtanH1)) = q11EdgeS004G019082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082P00AtanDown ^ 2) 0 5 q11EdgeS004G019082P00AtanH1 q11EdgeS004G019082P00AtanH0 q11EdgeS004G019082P00AtanH1_exact hBridge33
theorem q11EdgeS004G019082P00AtanP0_exact : (q11EdgeS004G019082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G019082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G019082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_69d4ebf4e8a96c90 : q11EdgeS004G019082P00AtanP1 = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G019082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P00AtanP1_exact : (q11EdgeS004G019082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G019082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G019082P00AtanP1 = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_69d4ebf4e8a96c90
  have hBridge2 : q11EdgeS004G019082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082P00AtanDown = N3.frac (-75312462647) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-75312462647 : Int) * (-75312462647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5671967029955770246609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P00AtanDown ^ 2) = (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) := pow_two q11EdgeS004G019082P00AtanDown
  have hBridge10 : (q11EdgeS004G019082P00AtanDown ^ 2) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5671967029955770246609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5671967029955770246609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P00AtanP0 * (q11EdgeS004G019082P00AtanDown ^ 2)) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5671967029955770246609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5671967029955770246609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P00AtanP0 * (q11EdgeS004G019082P00AtanDown ^ 2)) = q11EdgeS004G019082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P00AtanDown ^ 2) 0 q11EdgeS004G019082P00AtanP0 q11EdgeS004G019082P00AtanP1 q11EdgeS004G019082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8578fbc9e2210ebe : q11EdgeS004G019082P00AtanP2 = N3.frac (32171209988905281494044390873625028675998881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G019082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P00AtanP2_exact : (q11EdgeS004G019082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G019082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G019082P00AtanP2 = N3.frac (32171209988905281494044390873625028675998881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8578fbc9e2210ebe
  have hBridge2 : q11EdgeS004G019082P00AtanP1 = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_69d4ebf4e8a96c90
  have hBridge3 : q11EdgeS004G019082P00AtanDown = N3.frac (-75312462647) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-75312462647 : Int) * (-75312462647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5671967029955770246609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P00AtanDown ^ 2) = (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) := pow_two q11EdgeS004G019082P00AtanDown
  have hBridge10 : (q11EdgeS004G019082P00AtanDown ^ 2) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5671967029955770246609 : Int) * (5671967029955770246609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (32171209988905281494044390873625028675998881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P00AtanP1 * (q11EdgeS004G019082P00AtanDown ^ 2)) = N3.frac (32171209988905281494044390873625028675998881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32171209988905281494044390873625028675998881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (32171209988905281494044390873625028675998881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P00AtanP1 * (q11EdgeS004G019082P00AtanDown ^ 2)) = q11EdgeS004G019082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P00AtanDown ^ 2) 1 q11EdgeS004G019082P00AtanP1 q11EdgeS004G019082P00AtanP2 q11EdgeS004G019082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_07c77b22174b5f50 : q11EdgeS004G019082P00AtanP3 = N3.frac (182474042370854497742989569945095039789522959284348696252778044529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G019082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P00AtanP3_exact : (q11EdgeS004G019082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G019082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G019082P00AtanP3 = N3.frac (182474042370854497742989569945095039789522959284348696252778044529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_07c77b22174b5f50
  have hBridge2 : q11EdgeS004G019082P00AtanP2 = N3.frac (32171209988905281494044390873625028675998881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8578fbc9e2210ebe
  have hBridge3 : q11EdgeS004G019082P00AtanDown = N3.frac (-75312462647) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-75312462647 : Int) * (-75312462647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5671967029955770246609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P00AtanDown ^ 2) = (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) := pow_two q11EdgeS004G019082P00AtanDown
  have hBridge10 : (q11EdgeS004G019082P00AtanDown ^ 2) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32171209988905281494044390873625028675998881 : Int) * (5671967029955770246609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (182474042370854497742989569945095039789522959284348696252778044529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P00AtanP2 * (q11EdgeS004G019082P00AtanDown ^ 2)) = N3.frac (182474042370854497742989569945095039789522959284348696252778044529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (182474042370854497742989569945095039789522959284348696252778044529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (182474042370854497742989569945095039789522959284348696252778044529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P00AtanP2 * (q11EdgeS004G019082P00AtanDown ^ 2)) = q11EdgeS004G019082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P00AtanDown ^ 2) 2 q11EdgeS004G019082P00AtanP2 q11EdgeS004G019082P00AtanP3 q11EdgeS004G019082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_040968122f9b81ab : q11EdgeS004G019082P00AtanP4 = N3.frac (1034986752150238962231124474961342381124955665468910267134562337795047140161823113252161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G019082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P00AtanP4_exact : (q11EdgeS004G019082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G019082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G019082P00AtanP4 = N3.frac (1034986752150238962231124474961342381124955665468910267134562337795047140161823113252161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_040968122f9b81ab
  have hBridge2 : q11EdgeS004G019082P00AtanP3 = N3.frac (182474042370854497742989569945095039789522959284348696252778044529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_07c77b22174b5f50
  have hBridge3 : q11EdgeS004G019082P00AtanDown = N3.frac (-75312462647) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-75312462647 : Int) * (-75312462647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5671967029955770246609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P00AtanDown ^ 2) = (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) := pow_two q11EdgeS004G019082P00AtanDown
  have hBridge10 : (q11EdgeS004G019082P00AtanDown ^ 2) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (182474042370854497742989569945095039789522959284348696252778044529 : Int) * (5671967029955770246609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1034986752150238962231124474961342381124955665468910267134562337795047140161823113252161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P00AtanP3 * (q11EdgeS004G019082P00AtanDown ^ 2)) = N3.frac (1034986752150238962231124474961342381124955665468910267134562337795047140161823113252161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1034986752150238962231124474961342381124955665468910267134562337795047140161823113252161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1034986752150238962231124474961342381124955665468910267134562337795047140161823113252161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P00AtanP3 * (q11EdgeS004G019082P00AtanDown ^ 2)) = q11EdgeS004G019082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P00AtanDown ^ 2) 3 q11EdgeS004G019082P00AtanP3 q11EdgeS004G019082P00AtanP4 q11EdgeS004G019082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_423324f26c7a6d8c : q11EdgeS004G019082P00AtanP5 = N3.frac (5870410734637159791585796153525592111610278316975895002976231957960360651880258189347636020119723054972172049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G019082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P00AtanP5_exact : (q11EdgeS004G019082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G019082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G019082P00AtanP5 = N3.frac (5870410734637159791585796153525592111610278316975895002976231957960360651880258189347636020119723054972172049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_423324f26c7a6d8c
  have hBridge2 : q11EdgeS004G019082P00AtanP4 = N3.frac (1034986752150238962231124474961342381124955665468910267134562337795047140161823113252161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_040968122f9b81ab
  have hBridge3 : q11EdgeS004G019082P00AtanDown = N3.frac (-75312462647) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-75312462647 : Int) * (-75312462647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5671967029955770246609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P00AtanDown ^ 2) = (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) := pow_two q11EdgeS004G019082P00AtanDown
  have hBridge10 : (q11EdgeS004G019082P00AtanDown ^ 2) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1034986752150238962231124474961342381124955665468910267134562337795047140161823113252161 : Int) * (5671967029955770246609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5870410734637159791585796153525592111610278316975895002976231957960360651880258189347636020119723054972172049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P00AtanP4 * (q11EdgeS004G019082P00AtanDown ^ 2)) = N3.frac (5870410734637159791585796153525592111610278316975895002976231957960360651880258189347636020119723054972172049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5870410734637159791585796153525592111610278316975895002976231957960360651880258189347636020119723054972172049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5870410734637159791585796153525592111610278316975895002976231957960360651880258189347636020119723054972172049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P00AtanP4 * (q11EdgeS004G019082P00AtanDown ^ 2)) = q11EdgeS004G019082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P00AtanDown ^ 2) 4 q11EdgeS004G019082P00AtanP4 q11EdgeS004G019082P00AtanP5 q11EdgeS004G019082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2553fda4b58c3d40 : q11EdgeS004G019082P00AtanP6 = N3.frac (33296776139160402531619426479651475997592745508707388203762221174310363713839132126881204894383231696194313364398908163905106831841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G019082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P00AtanP6_exact : (q11EdgeS004G019082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G019082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G019082P00AtanP6 = N3.frac (33296776139160402531619426479651475997592745508707388203762221174310363713839132126881204894383231696194313364398908163905106831841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2553fda4b58c3d40
  have hBridge2 : q11EdgeS004G019082P00AtanP5 = N3.frac (5870410734637159791585796153525592111610278316975895002976231957960360651880258189347636020119723054972172049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_423324f26c7a6d8c
  have hBridge3 : q11EdgeS004G019082P00AtanDown = N3.frac (-75312462647) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-75312462647 : Int) * (-75312462647 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5671967029955770246609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082P00AtanDown ^ 2) = (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanDown) := pow_two q11EdgeS004G019082P00AtanDown
  have hBridge10 : (q11EdgeS004G019082P00AtanDown ^ 2) = N3.frac (5671967029955770246609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5870410734637159791585796153525592111610278316975895002976231957960360651880258189347636020119723054972172049 : Int) * (5671967029955770246609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (33296776139160402531619426479651475997592745508707388203762221174310363713839132126881204894383231696194313364398908163905106831841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082P00AtanP5 * (q11EdgeS004G019082P00AtanDown ^ 2)) = N3.frac (33296776139160402531619426479651475997592745508707388203762221174310363713839132126881204894383231696194313364398908163905106831841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33296776139160402531619426479651475997592745508707388203762221174310363713839132126881204894383231696194313364398908163905106831841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (33296776139160402531619426479651475997592745508707388203762221174310363713839132126881204894383231696194313364398908163905106831841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082P00AtanP5 * (q11EdgeS004G019082P00AtanDown ^ 2)) = q11EdgeS004G019082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082P00AtanDown ^ 2) 5 q11EdgeS004G019082P00AtanP5 q11EdgeS004G019082P00AtanP6 q11EdgeS004G019082P00AtanP5_exact hBridge19
def q11EdgeS004G019082P00AtanSeries : QI := ⟨((-10573859529470390403340163304192706956159587028383291426337982434327932191918490759901013069779146083848888576789697715201541773675107210984983788537535463146383 : Rat) / (45045 * 2 ^ 520)), ((-10573859529329753861792069359082003952722562195721418708455132072911323139691165964113796465808548456052224653835132957219084253314483794231596603527042012298353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G019082P00AtanShifted : QI := ⟨((5828076601970043094242457475150478602406772541654690359957035921802514472803986746500665717660674566411120879868370078556840263341453294780282217164325047555643402185091319713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1165615320396691048003892846012971442617712858959012401303136638743667999394598840065642233961797071031983740801809742033483639455208117383076101807369424431140175999613376531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G019082P00AtanPositive : QI := ⟨((3466659275295408337990700879560108248768173703827372910274419826590855431442341490456078955578180399265351624397760876848562203636738301698344652588353564397556807946815825901 : Rat) / (859165191650390625 * 2 ^ 520)), ((17333296376490453835804236092681260709790032337224035799836545725352107608101852335945885403468737067737914396783893192232819797461541772326126650474844600352885109309686413407 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G019082P00AtanValue : QI := ⟨((1292517899799 : Rat) / 1099511627776), ((1292517899801 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6fdbc74aa02f32ef : q11EdgeS004G019082P00AtanSeries.lo = N3.frac (-10573859529470390403340163304192706956159587028383291426337982434327932191918490759901013069779146083848888576789697715201541773675107210984983788537535463146383) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a337145fade9c60c : q11EdgeS004G019082P00AtanSeries.hi = N3.frac (-10573859529329753861792069359082003952722562195721418708455132072911323139691165964113796465808548456052224653835132957219084253314483794231596603527042012298353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P00AtanSeries_exact : atser q11EdgeS004G019082P00AtanRatio = q11EdgeS004G019082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G019082P00AtanRatio q11EdgeS004G019082P00AtanDown q11EdgeS004G019082P00AtanUp q11EdgeS004G019082P00AtanH0 q11EdgeS004G019082P00AtanP6 q11EdgeS004G019082P00AtanSeries
    q11EdgeS004G019082P00AtanDown_exact q11EdgeS004G019082P00AtanUp_exact q11EdgeS004G019082P00AtanH0_exact q11EdgeS004G019082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P00AtanDown = N3.frac (-75312462647) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G019082P00AtanUp = N3.frac (-37656231323) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G019082P00AtanH0 = N3.frac (8933541975784685667779264323977254420359613731024574668539192684868982619382767865430510712102862867964093008556826146340373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a34448bbe7721f8
  have hBridge7 : q11EdgeS004G019082P00AtanP6 = N3.frac (33296776139160402531619426479651475997592745508707388203762221174310363713839132126881204894383231696194313364398908163905106831841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2553fda4b58c3d40
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-75312462647 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75312462646 rfl
  have hBridge11 : q11EdgeS004G019082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-75312462647 : Int) * (8933541975784685667779264323977254420359613731024574668539192684868982619382767865430510712102862867964093008556826146340373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-672807046356690717869262095840676680010949045425136584763420355134730895611156923060707260579380230565309047644169820523132297310547331 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanH0) = N3.frac (-672807046356690717869262095840676680010949045425136584763420355134730895611156923060707260579380230565309047644169820523132297310547331) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G019082P00AtanDown) = N3.frac (75312462647) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-75312462647) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (75312462647 : Int) * (33296776139160402531619426479651475997592745508707388203762221174310363713839132126881204894383231696194313364398908163905106831841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2507662209246038689604072293168314491647120708042702187348770707060001743183493835272638408214590717222780677310105670701686711925569822743127 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G019082P00AtanDown) * q11EdgeS004G019082P00AtanP6) = N3.frac (2507662209246038689604072293168314491647120708042702187348770707060001743183493835272638408214590717222780677310105670701686711925569822743127) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2507662209246038689604072293168314491647120708042702187348770707060001743183493835272638408214590717222780677310105670701686711925569822743127 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2507662209246038689604072293168314491647120708042702187348770707060001743183493835272638408214590717222780677310105670701686711925569822743127 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G019082P00AtanDown) * q11EdgeS004G019082P00AtanP6) / (13 : Rat)) = N3.frac (2507662209246038689604072293168314491647120708042702187348770707060001743183493835272638408214590717222780677310105670701686711925569822743127) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-672807046356690717869262095840676680010949045425136584763420355134730895611156923060707260579380230565309047644169820523132297310547331 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2507662209246038689604072293168314491647120708042702187348770707060001743183493835272638408214590717222780677310105670701686711925569822743127 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10573859529470390403340163304192706956159587028383291426337982434327932191918490759901013069779146083848888576789697715201541773675107210984983788537535463146383 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanH0) - (((-q11EdgeS004G019082P00AtanDown) * q11EdgeS004G019082P00AtanP6) / (13 : Rat))) = N3.frac (-10573859529470390403340163304192706956159587028383291426337982434327932191918490759901013069779146083848888576789697715201541773675107210984983788537535463146383) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-672807046356690717869262095840676680010949045425136584763420355134730895611156923060707260579380230565309047644169820523132297310547331 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2507662209246038689604072293168314491647120708042702187348770707060001743183493835272638408214590717222780677310105670701686711925569822743127 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10573859529470373025241053229144587999938595371963864311791475698401773864937490834088932808166867644464719649676027361331448014642809248296070144338663853276273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanH0) + (((-q11EdgeS004G019082P00AtanDown) * q11EdgeS004G019082P00AtanP6) / (13 : Rat))) = N3.frac (-10573859529470373025241053229144587999938595371963864311791475698401773864937490834088932808166867644464719649676027361331448014642809248296070144338663853276273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-37656231323 : Int) * 1099511627776 - (-75312462647 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G019082P00AtanUp - q11EdgeS004G019082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-10573859529470373025241053229144587999938595371963864311791475698401773864937490834088932808166867644464719649676027361331448014642809248296070144338663853276273 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10573859529329753861792069359082003952722562195721418708455132072911323139691165964113796465808548456052224653835132957219084253314483794231596603527042012298353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanH0) + (((-q11EdgeS004G019082P00AtanDown) * q11EdgeS004G019082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G019082P00AtanUp - q11EdgeS004G019082P00AtanDown)) = N3.frac (-10573859529329753861792069359082003952722562195721418708455132072911323139691165964113796465808548456052224653835132957219084253314483794231596603527042012298353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G019082P00AtanSeries.lo = N3.frac (-10573859529470390403340163304192706956159587028383291426337982434327932191918490759901013069779146083848888576789697715201541773675107210984983788537535463146383) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fdbc74aa02f32ef
  have hBridge53 : q11EdgeS004G019082P00AtanSeries.hi = N3.frac (-10573859529329753861792069359082003952722562195721418708455132072911323139691165964113796465808548456052224653835132957219084253314483794231596603527042012298353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a337145fade9c60c
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-10573859529470390403340163304192706956159587028383291426337982434327932191918490759901013069779146083848888576789697715201541773675107210984983788537535463146383 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10573859529470390403340163304192706956159587028383291426337982434327932191918490759901013069779146083848888576789697715201541773675107210984983788537535463146383 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanH0) - (((-q11EdgeS004G019082P00AtanDown) * q11EdgeS004G019082P00AtanP6) / (13 : Rat))) = q11EdgeS004G019082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-10573859529329753861792069359082003952722562195721418708455132072911323139691165964113796465808548456052224653835132957219084253314483794231596603527042012298353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10573859529329753861792069359082003952722562195721418708455132072911323139691165964113796465808548456052224653835132957219084253314483794231596603527042012298353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G019082P00AtanDown * q11EdgeS004G019082P00AtanH0) + (((-q11EdgeS004G019082P00AtanDown) * q11EdgeS004G019082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G019082P00AtanUp - q11EdgeS004G019082P00AtanDown)) = q11EdgeS004G019082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_bff0da381d6eabc6 : q11EdgeS004G019082P00AtanShifted.lo = N3.frac (5828076601970043094242457475150478602406772541654690359957035921802514472803986746500665717660674566411120879868370078556840263341453294780282217164325047555643402185091319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d8c76a713cd30af : q11EdgeS004G019082P00AtanShifted.hi = N3.frac (1165615320396691048003892846012971442617712858959012401303136638743667999394598840065642233961797071031983740801809742033483639455208117383076101807369424431140175999613376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P00AtanShifted_exact : atanS q11EdgeS004G019082P00AtanReduced = q11EdgeS004G019082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G019082P00AtanReduced q11EdgeS004G019082P00AtanRatio q11EdgeS004G019082P00AtanIndex q11EdgeS004G019082P00AtanSeries q11EdgeS004G019082P00AtanShifted
    q11EdgeS004G019082P00AtanIndex_exact q11EdgeS004G019082P00AtanRatio_exact q11EdgeS004G019082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G019082P00AtanSeries.lo = N3.frac (-10573859529470390403340163304192706956159587028383291426337982434327932191918490759901013069779146083848888576789697715201541773675107210984983788537535463146383) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fdbc74aa02f32ef
  have hBridge9 : q11EdgeS004G019082P00AtanSeries.hi = N3.frac (-10573859529329753861792069359082003952722562195721418708455132072911323139691165964113796465808548456052224653835132957219084253314483794231596603527042012298353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a337145fade9c60c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10573859529470390403340163304192706956159587028383291426337982434327932191918490759901013069779146083848888576789697715201541773675107210984983788537535463146383 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5828076601970043094242457475150478602406772541654690359957035921802514472803986746500665717660674566411120879868370078556840263341453294780282217164325047555643402185091319713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G019082P00AtanSeries.lo) = N3.frac (5828076601970043094242457475150478602406772541654690359957035921802514472803986746500665717660674566411120879868370078556840263341453294780282217164325047555643402185091319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10573859529329753861792069359082003952722562195721418708455132072911323139691165964113796465808548456052224653835132957219084253314483794231596603527042012298353 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1165615320396691048003892846012971442617712858959012401303136638743667999394598840065642233961797071031983740801809742033483639455208117383076101807369424431140175999613376531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G019082P00AtanSeries.hi) = N3.frac (1165615320396691048003892846012971442617712858959012401303136638743667999394598840065642233961797071031983740801809742033483639455208117383076101807369424431140175999613376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G019082P00AtanShifted.lo = N3.frac (5828076601970043094242457475150478602406772541654690359957035921802514472803986746500665717660674566411120879868370078556840263341453294780282217164325047555643402185091319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bff0da381d6eabc6
  have hBridge21 : q11EdgeS004G019082P00AtanShifted.hi = N3.frac (1165615320396691048003892846012971442617712858959012401303136638743667999394598840065642233961797071031983740801809742033483639455208117383076101807369424431140175999613376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d8c76a713cd30af
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5828076601970043094242457475150478602406772541654690359957035921802514472803986746500665717660674566411120879868370078556840263341453294780282217164325047555643402185091319713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5828076601970043094242457475150478602406772541654690359957035921802514472803986746500665717660674566411120879868370078556840263341453294780282217164325047555643402185091319713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G019082P00AtanSeries.lo) = q11EdgeS004G019082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1165615320396691048003892846012971442617712858959012401303136638743667999394598840065642233961797071031983740801809742033483639455208117383076101807369424431140175999613376531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1165615320396691048003892846012971442617712858959012401303136638743667999394598840065642233961797071031983740801809742033483639455208117383076101807369424431140175999613376531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G019082P00AtanSeries.hi) = q11EdgeS004G019082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G019082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2eb6f9585262d514 : q11EdgeS004G019082P00AtanPositive.lo = N3.frac (3466659275295408337990700879560108248768173703827372910274419826590855431442341490456078955578180399265351624397760876848562203636738301698344652588353564397556807946815825901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c2e4a6cc1f87be78 : q11EdgeS004G019082P00AtanPositive.hi = N3.frac (17333296376490453835804236092681260709790032337224035799836545725352107608101852335945885403468737067737914396783893192232819797461541772326126650474844600352885109309686413407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G019082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082P00AtanPositive_exact : atanP q11EdgeS004G019082P00AtanMagnitude = q11EdgeS004G019082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G019082P00AtanMagnitude q11EdgeS004G019082P00AtanReduced q11EdgeS004G019082P00AtanShifted q11EdgeS004G019082P00AtanPositive
    q11EdgeS004G019082P00AtanReduced_exact q11EdgeS004G019082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P00AtanMagnitude = N3.frac (419586648068528506599) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (1 : Int) * 175057792790000000000 < (419586648068528506599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244528855278528506598 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G019082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G019082P00AtanShifted.lo = N3.frac (5828076601970043094242457475150478602406772541654690359957035921802514472803986746500665717660674566411120879868370078556840263341453294780282217164325047555643402185091319713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bff0da381d6eabc6
  have hBridge24 : q11EdgeS004G019082P00AtanShifted.hi = N3.frac (1165615320396691048003892846012971442617712858959012401303136638743667999394598840065642233961797071031983740801809742033483639455208117383076101807369424431140175999613376531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d8c76a713cd30af
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1165615320396691048003892846012971442617712858959012401303136638743667999394598840065642233961797071031983740801809742033483639455208117383076101807369424431140175999613376531 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3466659275295408337990700879560108248768173703827372910274419826590855431442341490456078955578180399265351624397760876848562203636738301698344652588353564397556807946815825901 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082P00AtanShifted.hi) = N3.frac (3466659275295408337990700879560108248768173703827372910274419826590855431442341490456078955578180399265351624397760876848562203636738301698344652588353564397556807946815825901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5828076601970043094242457475150478602406772541654690359957035921802514472803986746500665717660674566411120879868370078556840263341453294780282217164325047555643402185091319713 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17333296376490453835804236092681260709790032337224035799836545725352107608101852335945885403468737067737914396783893192232819797461541772326126650474844600352885109309686413407 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082P00AtanShifted.lo) = N3.frac (17333296376490453835804236092681260709790032337224035799836545725352107608101852335945885403468737067737914396783893192232819797461541772326126650474844600352885109309686413407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G019082P00AtanPositive.lo = N3.frac (3466659275295408337990700879560108248768173703827372910274419826590855431442341490456078955578180399265351624397760876848562203636738301698344652588353564397556807946815825901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2eb6f9585262d514
  have hBridge46 : q11EdgeS004G019082P00AtanPositive.hi = N3.frac (17333296376490453835804236092681260709790032337224035799836545725352107608101852335945885403468737067737914396783893192232819797461541772326126650474844600352885109309686413407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2e4a6cc1f87be78
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3466659275295408337990700879560108248768173703827372910274419826590855431442341490456078955578180399265351624397760876848562203636738301698344652588353564397556807946815825901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3466659275295408337990700879560108248768173703827372910274419826590855431442341490456078955578180399265351624397760876848562203636738301698344652588353564397556807946815825901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082P00AtanShifted.hi) = q11EdgeS004G019082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17333296376490453835804236092681260709790032337224035799836545725352107608101852335945885403468737067737914396783893192232819797461541772326126650474844600352885109309686413407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17333296376490453835804236092681260709790032337224035799836545725352107608101852335945885403468737067737914396783893192232819797461541772326126650474844600352885109309686413407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082P00AtanShifted.lo) = q11EdgeS004G019082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G019082P00AtanValue_exact : atanI q11EdgeS004G019082P00AtanArgument = q11EdgeS004G019082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G019082P00AtanArgument q11EdgeS004G019082P00AtanMagnitude q11EdgeS004G019082P00AtanPositive q11EdgeS004G019082P00AtanValue
    q11EdgeS004G019082P00AtanMagnitude_exact q11EdgeS004G019082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P00AtanArgument = N3.frac (419586648068528506599) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (0 : Int) * 175057792790000000000 ≤ (419586648068528506599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419586648068528506599 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G019082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082P00AtanPositive.lo = N3.frac (3466659275295408337990700879560108248768173703827372910274419826590855431442341490456078955578180399265351624397760876848562203636738301698344652588353564397556807946815825901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2eb6f9585262d514
  have hBridge10 : q11EdgeS004G019082P00AtanPositive.hi = N3.frac (17333296376490453835804236092681260709790032337224035799836545725352107608101852335945885403468737067737914396783893192232819797461541772326126650474844600352885109309686413407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2e4a6cc1f87be78
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1292517899799 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3466659275295408337990700879560108248768173703827372910274419826590855431442341490456078955578180399265351624397760876848562203636738301698344652588353564397556807946815825901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 733324916631585437879622565338794047460419546575892205334605027957905003282426203830392783019800457250400811395845929061544385883067223274299077921003221434081172486331826176 rfl
  have hInt13 : (3466659275295408337990700879560108248768173703827372910274419826590855431442341490456078955578180399265351624397760876848562203636738301698344652588353564397556807946815825901 : Int) * 1099511627776 < ((1292517899799 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2215672682022048772815260032533190028771553272704304863510892165559901933898545102663945243156606597926833002334672938910659440539120927327444592584265616965918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G019082P00AtanPositive.lo) = N3.frac (1292517899799) 1099511627776 := root129_rdn_cert (1292517899799 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1292517899801 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17333296376490453835804236092681260709790032337224035799836545725352107608101852335945885403468737067737914396783893192232819797461541772326126650474844600352885109309686413407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3668446906196886294858926001108564347251043698888288952800485201283719526029025693434253737558604076630291111900702953766544167860327299664570658876928955005000089241839992831 rfl
  have hInt17 : (17333296376490453835804236092681260709790032337224035799836545725352107608101852335945885403468737067737914396783893192232819797461541772326126650474844600352885109309686413407 : Int) * 1099511627776 ≤ (1292517899801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11076541087071284758615486988251356033908820397512696391427000766305315159875830839037436393323431199255877956751891386094474964250613453344147693649415236994999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G019082P00AtanPositive.hi) = N3.frac (1292517899801) 1099511627776 := root129_rup_cert (1292517899801 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G019082P00AtanValue.lo = N3.frac (1292517899799) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G019082P00AtanValue.hi = N3.frac (1292517899801) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1292517899799 : Int) * 1099511627776 = (1292517899799 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G019082P00AtanPositive.lo) = q11EdgeS004G019082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1292517899801 : Int) * 1099511627776 = (1292517899801 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G019082P00AtanPositive.hi) = q11EdgeS004G019082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G019082P00 : EV := ⟨⟨((176392530249 : Rat) / 549755813888), ((352785060503 : Rat) / 1099511627776)⟩, ⟨((1505958433059 : Rat) / 2199023255552), ((1505958433061 : Rat) / 2199023255552)⟩, ⟨((1292517899799 : Rat) / 1099511627776), ((1292517899801 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G019082P00AtU_exact : edge q11EdgeS004G019082P00U q11EdgeS004G019082Y = q11EdgeS004G019082P00 := by
  refine q11Edge082_exact q11EdgeS004G019082P00U q11EdgeS004G019082Y q11EdgeS004G019082P00LogArgument q11EdgeS004G019082P00AtanArgument q11EdgeS004G019082P00LogValue q11EdgeS004G019082P00AtanValue q11EdgeS004G019082P00
    q11EdgeS004G019082P00LogArgument_exact q11EdgeS004G019082P00AtanArgument_exact q11EdgeS004G019082P00LogValue_exact q11EdgeS004G019082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082P00U = N3.frac (419586648068528506599) (229218770443457005000) := rfl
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
  have hInt18 : (0 : Int) * 229218770443457005000 ≤ (419586648068528506599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 419586648068528506599 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G019082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (45843754088691401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45843754088691400 rfl
  have hInt22 : (0 : Int) * 45843754088691401 ≤ (35011558558000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35011558558000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G019082P00LogValue.lo = N3.frac (1505958433059) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G019082P00LogValue.hi = N3.frac (1505958433061) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1505958433059 : Int) * (2199023255552 : Int) = (1505958433059 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P00LogValue.lo) = N3.frac (1505958433059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1505958433061 : Int) * (2199023255552 : Int) = (1505958433061 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P00LogValue.hi) = N3.frac (1505958433061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G019082P00AtanValue.lo = N3.frac (1292517899799) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G019082P00AtanValue.hi = N3.frac (1292517899801) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1505958433059 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-693064822493 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P00LogValue.lo) - (1 : Rat)) = N3.frac (-693064822493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (419586648068528506599 : Int) * (-693064822493 : Int) * (504057406814197377872439541760000 : Int) = (-290800745764047570725746314131307 : Int) * 229218770443457005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P00LogValue.lo) - (1 : Rat))) = N3.frac (-290800745764047570725746314131307) (504057406814197377872439541760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35011558558000000 : Int) * (1292517899799 : Int) * (393794849073591701462843392 : Int) = (353539579188092694764390625 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G019082Y * q11EdgeS004G019082P00AtanValue.lo) = N3.frac (353539579188092694764390625) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-290800745764047570725746314131307 : Int) * 393794849073591701462843392 + (353539579188092694764390625 : Int) * 504057406814197377872439541760000) * (504057406814197377872439541760000 : Int) = (161729915596711078572673685868693 : Int) * 504057406814197377872439541760000 * 393794849073591701462843392 := rfl
  have hBridge57 : ((q11EdgeS004G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P00AtanValue.lo)) = N3.frac (161729915596711078572673685868693) (504057406814197377872439541760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1505958433061 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-693064822491 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P00LogValue.hi) - (1 : Rat)) = N3.frac (-693064822491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (419586648068528506599 : Int) * (-693064822491 : Int) * (504057406814197377872439541760000 : Int) = (-290800745763208397429609257118109 : Int) * 229218770443457005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P00LogValue.hi) - (1 : Rat))) = N3.frac (-290800745763208397429609257118109) (504057406814197377872439541760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35011558558000000 : Int) * (1292517899801 : Int) * (393794849073591701462843392 : Int) = (353539579188639750366859375 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G019082Y * q11EdgeS004G019082P00AtanValue.hi) = N3.frac (353539579188639750366859375) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (504057406814197377872439541760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (61105274192532110300938240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-290800745763208397429609257118109 : Int) * 393794849073591701462843392 + (353539579188639750366859375 : Int) * 504057406814197377872439541760000) * (61105274192532110300938240000 : Int) = (19606002618287123656197204859 : Int) * 504057406814197377872439541760000 * 393794849073591701462843392 := rfl
  have hBridge77 : ((q11EdgeS004G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P00AtanValue.hi)) = N3.frac (19606002618287123656197204859) (61105274192532110300938240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (504057406814197377872439541760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (352785060498 : Int) * 504057406814197377872439541760000 ≤ (161729915596711078572673685868693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 403268955371528795319331631136768 rfl
  have hInt80 : (161729915596711078572673685868693 : Int) * 1099511627776 < ((352785060498 : Int)+1) * 504057406814197377872439541760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100788451442668582553107910623231 rfl
  have hBridge81 : (rdn ((q11EdgeS004G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P00AtanValue.lo))) = N3.frac (352785060498) 1099511627776 := root129_rdn_cert (352785060498 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (61105274192532110300938240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((352785060503 : Int)-1) * 61105274192532110300938240000 < (19606002618287123656197204859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9653587072150878815030083583 rfl
  have hInt84 : (19606002618287123656197204859 : Int) * 1099511627776 ≤ (352785060503 : Int) * 61105274192532110300938240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51451687120381231485908156416 rfl
  have hBridge85 : (rup ((q11EdgeS004G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P00AtanValue.hi))) = N3.frac (352785060503) 1099511627776 := root129_rup_cert (352785060503 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G019082P00.g.lo = N3.frac (176392530249) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (352785060498 : Int) * 549755813888 = (176392530249 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P00AtanValue.lo))) = q11EdgeS004G019082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G019082P00.g.hi = N3.frac (352785060503) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (352785060503 : Int) * 1099511627776 = (352785060503 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082P00AtanValue.hi))) = q11EdgeS004G019082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G019082P00.l.lo = N3.frac (1505958433059) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1505958433059 : Int) * 2199023255552 = (1505958433059 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P00LogValue.lo) = q11EdgeS004G019082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G019082P00.l.hi = N3.frac (1505958433061) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1505958433061 : Int) * 2199023255552 = (1505958433061 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082P00LogValue.hi) = q11EdgeS004G019082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G019082P00.a.lo = N3.frac (1292517899799) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1292517899799 : Int) * 1099511627776 = (1292517899799 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G019082P00AtanValue.lo = q11EdgeS004G019082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G019082P00.a.hi = N3.frac (1292517899801) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1292517899801 : Int) * 1099511627776 = (1292517899801 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G019082P00AtanValue.hi = q11EdgeS004G019082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G019082P00_exact : edge (q11EdgeS004G019082X - pinnedEdge 0) q11EdgeS004G019082Y = q11EdgeS004G019082P00 := by
  rw [q11EdgeS004G019082P00U_exact]
  exact q11EdgeS004G019082P00AtU_exact

end Li2Lean.P0.Q11Data
end
