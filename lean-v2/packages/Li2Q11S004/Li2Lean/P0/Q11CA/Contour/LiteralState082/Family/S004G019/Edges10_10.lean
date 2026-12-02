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
def q11EdgeS004G019082F01U : Rat := ((820719496344578265349 : Rat) / 229218770443457005000)
def q11EdgeS004G019082F01LogArgument : Rat := ((704225722496604792642405269158925854091801 : Rat) / 52541244723610238664621815283570025000000)
def q11EdgeS004G019082F01AtanArgument : Rat := ((820719496344578265349 : Rat) / 175057792790000000000)
theorem q11EdgeS004G019082F01U_exact : q11EdgeS004G019082X + frequencyEdge 1 = q11EdgeS004G019082F01U := by
  have hBridge1 : q11EdgeS004G019082X = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((476891340679392757849 : Int) * 2 + (3 : Int) * 229218770443457005000) * (229218770443457005000 : Int) = (820719496344578265349 : Int) * 229218770443457005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G019082X + frequencyEdge 1) = N3.frac (820719496344578265349) (229218770443457005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G019082F01U = N3.frac (820719496344578265349) (229218770443457005000) := rfl
  have hInt9 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (820719496344578265349 : Int) * 229218770443457005000 = (820719496344578265349 : Int) * 229218770443457005000 := rfl
  have hBridge12 : (q11EdgeS004G019082X + frequencyEdge 1) = q11EdgeS004G019082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G019082F01LogArgument_exact : q11EdgeS004G019082F01U ^ 2 + q11EdgeS004G019082Y ^ 2 = q11EdgeS004G019082F01LogArgument := by
  have hBridge1 : q11EdgeS004G019082F01U = N3.frac (820719496344578265349) (229218770443457005000) := rfl
  have hInt2 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (820719496344578265349 : Int) * (820719496344578265349 : Int) * (52541244723610238664621815283570025000000 : Int) = (673580491680098216658305269158925854091801 : Int) * 229218770443457005000 * 229218770443457005000 := rfl
  have hBridge6 : (q11EdgeS004G019082F01U * q11EdgeS004G019082F01U) = N3.frac (673580491680098216658305269158925854091801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F01U ^ 2) = (q11EdgeS004G019082F01U * q11EdgeS004G019082F01U) := pow_two q11EdgeS004G019082F01U
  have hBridge8 : (q11EdgeS004G019082F01U ^ 2) = N3.frac (673580491680098216658305269158925854091801) (52541244723610238664621815283570025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((673580491680098216658305269158925854091801 : Int) * 2101649788944409546584872611342801 + (1225809232660263039364000000000000 : Int) * 52541244723610238664621815283570025000000) * (52541244723610238664621815283570025000000 : Int) = (704225722496604792642405269158925854091801 : Int) * 52541244723610238664621815283570025000000 * 2101649788944409546584872611342801 := rfl
  have hBridge21 : ((q11EdgeS004G019082F01U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = N3.frac (704225722496604792642405269158925854091801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G019082F01LogArgument = N3.frac (704225722496604792642405269158925854091801) (52541244723610238664621815283570025000000) := rfl
  have hInt23 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (704225722496604792642405269158925854091801 : Int) * 52541244723610238664621815283570025000000 = (704225722496604792642405269158925854091801 : Int) * 52541244723610238664621815283570025000000 := rfl
  have hBridge26 : ((q11EdgeS004G019082F01U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = q11EdgeS004G019082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G019082F01AtanArgument_exact : q11EdgeS004G019082F01U / q11EdgeS004G019082Y = q11EdgeS004G019082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G019082F01U = N3.frac (820719496344578265349) (229218770443457005000) := rfl
  have hBridge2 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35011558558000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (820719496344578265349 : Int) * 45843754088691401 * (175057792790000000000 : Int) = (820719496344578265349 : Int) * 229218770443457005000 * (35011558558000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G019082F01U / q11EdgeS004G019082Y) = N3.frac (820719496344578265349) (175057792790000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G019082F01AtanArgument = N3.frac (820719496344578265349) (175057792790000000000) := rfl
  have hInt10 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (820719496344578265349 : Int) * 175057792790000000000 = (820719496344578265349 : Int) * 175057792790000000000 := rfl
  have hBridge13 : (q11EdgeS004G019082F01U / q11EdgeS004G019082Y) = q11EdgeS004G019082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G019082F01LogK : Int := 4
def q11EdgeS004G019082F01LogDown : Rat := ((921067314041 : Rat) / 1099511627776)
def q11EdgeS004G019082F01LogUp : Rat := ((460533657021 : Rat) / 549755813888)
def q11EdgeS004G019082F01LogY : Rat := ((-178444313735 : Rat) / 2020578941817)
theorem q11EdgeS004G019082F01LogK_exact : logRed q11EdgeS004G019082F01LogArgument = q11EdgeS004G019082F01LogK := by
  have hBridge1 : q11EdgeS004G019082F01LogArgument = N3.frac (704225722496604792642405269158925854091801) (52541244723610238664621815283570025000000) := rfl
  have hInt2 : (52541244723610238664621815283570025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-17762437584328268720159952824549608851799 : Int) * 704225722496604792642405269158925854091801 + (238075163748517193419901108469932565568542 : Int) * 52541244723610238664621815283570025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G019082F01LogArgument.num = (704225722496604792642405269158925854091801 : Int) ∧ q11EdgeS004G019082F01LogArgument.den = (52541244723610238664621815283570025000000 : Nat) := N3.canonical hInt2 (-17762437584328268720159952824549608851799) (238075163748517193419901108469932565568542) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 704225722496604792642405269158925854091801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (704225722496604792642405269158925854091801 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 704225722496604792642405269158925854091801 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 52541244723610238664621815283570025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (52541244723610238664621815283570025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 52541244723610238664621815283570025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (840659915577763818633949044537120400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (704225722496604792642405269158925854091801 : Int) * 1 * (840659915577763818633949044537120400000000 : Int) = (704225722496604792642405269158925854091801 : Int) * 52541244723610238664621815283570025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G019082F01LogArgument / pow2z (4 : Int)) = N3.frac (704225722496604792642405269158925854091801) (840659915577763818633949044537120400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (840659915577763818633949044537120400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840659915577763818633949044537120399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (704225722496604792642405269158925854091801 : Int) * 3 ≤ (4 : Int) * 840659915577763818633949044537120400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1249962494821240896608580370671704037724597 rfl
  have hBridge42 : (q11EdgeS004G019082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (840659915577763818633949044537120400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840659915577763818633949044537120399999999 rfl
  have hInt45 : (2 : Int) * 840659915577763818633949044537120400000000 ≤ (704225722496604792642405269158925854091801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431357336334286740659317718402536762275403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G019082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 135 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G019082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G019082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 704225722496604792642405269158925854091801 : Int) - (Nat.log2 52541244723610238664621815283570025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G019082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G019082F01LogDown_exact : rdn (q11EdgeS004G019082F01LogArgument / pow2z q11EdgeS004G019082F01LogK) = q11EdgeS004G019082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G019082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G019082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F01LogArgument = N3.frac (704225722496604792642405269158925854091801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840659915577763818633949044537120400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (704225722496604792642405269158925854091801 : Int) * 1 * (840659915577763818633949044537120400000000 : Int) = (704225722496604792642405269158925854091801 : Int) * 52541244723610238664621815283570025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F01LogArgument / pow2z q11EdgeS004G019082F01LogK) = N3.frac (704225722496604792642405269158925854091801) (840659915577763818633949044537120400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (840659915577763818633949044537120400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (921067314041 : Int) * 840659915577763818633949044537120400000000 ≤ (704225722496604792642405269158925854091801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 826863097371053548146205323539651245464576 rfl
  have hInt18 : (704225722496604792642405269158925854091801 : Int) * 1099511627776 < ((921067314041 : Int)+1) * 840659915577763818633949044537120400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13796818206710270487743720997469154535423 rfl
  have hBridge19 : (rdn (q11EdgeS004G019082F01LogArgument / pow2z q11EdgeS004G019082F01LogK)) = N3.frac (921067314041) 1099511627776 := root129_rdn_cert (921067314041 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082F01LogDown = N3.frac (921067314041) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (921067314041 : Int) * 1099511627776 = (921067314041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G019082F01LogArgument / pow2z q11EdgeS004G019082F01LogK)) = q11EdgeS004G019082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082F01LogUp_exact : rup (q11EdgeS004G019082F01LogArgument / pow2z q11EdgeS004G019082F01LogK) = q11EdgeS004G019082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G019082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G019082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F01LogArgument = N3.frac (704225722496604792642405269158925854091801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840659915577763818633949044537120400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (704225722496604792642405269158925854091801 : Int) * 1 * (840659915577763818633949044537120400000000 : Int) = (704225722496604792642405269158925854091801 : Int) * 52541244723610238664621815283570025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F01LogArgument / pow2z q11EdgeS004G019082F01LogK) = N3.frac (704225722496604792642405269158925854091801) (840659915577763818633949044537120400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (840659915577763818633949044537120400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((921067314042 : Int)-1) * 840659915577763818633949044537120400000000 < (704225722496604792642405269158925854091801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826863097371053548146205323539651245464575 rfl
  have hInt18 : (704225722496604792642405269158925854091801 : Int) * 1099511627776 ≤ (921067314042 : Int) * 840659915577763818633949044537120400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13796818206710270487743720997469154535424 rfl
  have hBridge19 : (rup (q11EdgeS004G019082F01LogArgument / pow2z q11EdgeS004G019082F01LogK)) = N3.frac (921067314042) 1099511627776 := root129_rup_cert (921067314042 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082F01LogUp = N3.frac (460533657021) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (921067314042 : Int) * 549755813888 = (460533657021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G019082F01LogArgument / pow2z q11EdgeS004G019082F01LogK)) = q11EdgeS004G019082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082F01LogY_exact : logCoordinate q11EdgeS004G019082F01LogDown = q11EdgeS004G019082F01LogY := by
  have hBridge1 : q11EdgeS004G019082F01LogDown = N3.frac (921067314041) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((921067314041 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-178444313735 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G019082F01LogDown - (1 : Rat)) = N3.frac (-178444313735) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((921067314041 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2020578941817 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G019082F01LogDown + (1 : Rat)) = N3.frac (2020578941817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-178444313735 : Int) * 1099511627776 * (2020578941817 : Int) = (-178444313735 : Int) * 1099511627776 * (2020578941817 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G019082F01LogDown - (1 : Rat)) / (q11EdgeS004G019082F01LogDown + (1 : Rat))) = N3.frac (-178444313735) (2020578941817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G019082F01LogDown = ((q11EdgeS004G019082F01LogDown - (1 : Rat)) / (q11EdgeS004G019082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G019082F01LogDown = N3.frac (-178444313735) (2020578941817) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G019082F01LogY = N3.frac (-178444313735) (2020578941817) := rfl
  have hInt23 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-178444313735 : Int) * 2020578941817 = (-178444313735 : Int) * 2020578941817 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G019082F01LogDown = q11EdgeS004G019082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G019082F01LogH0 : Rat := ((87575342427415017490245241725205317524270853361137393720827311460600955815016600871346617396239207380456114061597386365744348 : Rat) / 87347192475342168371209029543050424770507598217737027054398401508304264519077569015092357354117550347962320813278129434376573)
def q11EdgeS004G019082F01LogH1 : Rat := ((7164979548639383521960806313456153742928793895770482705587663950017594421710858250377292234565640079 : Rat) / 21394261771420750589057107543513936249225855220885910348439191549299970707580650590971080679831225357)
def q11EdgeS004G019082F01LogH2 : Rat := ((5269544147325204188604156794908702277934854943462031740284356927688384993888 : Rat) / 26200867124223063433998799608160805843768654311852375015360066316309039170065)
def q11EdgeS004G019082F01LogH3 : Rat := ((184475713442189658943326454490586925442134424739031 : Rat) / 1283494509688061655698118938664090662290050116278317)
def q11EdgeS004G019082F01LogH4 : Rat := ((5021857024355175352303156 : Rat) / 44910131861257382183876379)
def q11EdgeS004G019082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082F01LogP1 : Rat := ((31842373104355109650225 : Rat) / 4082739260114307471261489)
def q11EdgeS004G019082F01LogP2 : Rat := ((1013936724916957662766716877960482921842550625 : Rat) / 16668759866078722801274271930702476133637014497121)
def q11EdgeS004G019082F01LogP3 : Rat := ((32286151499013638030125150618947954101634719246005984164965605140625 : Rat) / 68054200322657307620776102878339755438360141069746428611324847574828673169)
def q11EdgeS004G019082F01LogP4 : Rat := ((1028067682135326274105574730256119786710989916790122968849715944979999462490642805687890625 : Rat) / 277847555472996760896845552513168003236699418453063770758950539601298320877670786895728320517288641)
def q11EdgeS004G019082F01LogP5 : Rat := ((32736114711082611393854586641483406844952091369737650868667667246674039902158954281252926830056989480361806640625 : Rat) / 1134379123056391797028688695364291230785812963866714637070109110497457980767241156040160485118409744778731439133482200446449)
def q11EdgeS004G019082F01LogP6 : Rat := ((1042395578617260586014537263622960226758761102480137001529795342199900924363262184442377208191854153738062783513473879412601426025390625 : Rat) / 4631374181556369992679380282094359363829575571156314028208355815262360194126590124558089115420489455914510938107108251421891346931863783233020502561)
theorem q11EdgeS004G019082F01LogH6_exact : hsum (q11EdgeS004G019082F01LogY ^ 2) 6 0 = q11EdgeS004G019082F01LogH6 := by
  have hBridge1 : q11EdgeS004G019082F01LogY = N3.frac (-178444313735) (2020578941817) := rfl
  have hInt2 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178444313735 : Int) * (-178444313735 : Int) * (4082739260114307471261489 : Int) = (31842373104355109650225 : Int) * 2020578941817 * 2020578941817 := rfl
  have hBridge6 : (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) = N3.frac (31842373104355109650225) (4082739260114307471261489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F01LogY ^ 2) = (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) := pow_two q11EdgeS004G019082F01LogY
  have hBridge8 : (q11EdgeS004G019082F01LogY ^ 2) = N3.frac (31842373104355109650225) (4082739260114307471261489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G019082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G019082F01LogH5_exact : hsum (q11EdgeS004G019082F01LogY ^ 2) 5 1 = q11EdgeS004G019082F01LogH5 := by
  have hBridge1 : q11EdgeS004G019082F01LogY = N3.frac (-178444313735) (2020578941817) := rfl
  have hInt2 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178444313735 : Int) * (-178444313735 : Int) * (4082739260114307471261489 : Int) = (31842373104355109650225 : Int) * 2020578941817 * 2020578941817 := rfl
  have hBridge6 : (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) = N3.frac (31842373104355109650225) (4082739260114307471261489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F01LogY ^ 2) = (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) := pow_two q11EdgeS004G019082F01LogY
  have hBridge8 : (q11EdgeS004G019082F01LogY ^ 2) = N3.frac (31842373104355109650225) (4082739260114307471261489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31842373104355109650225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4082739260114307471261489 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G019082F01LogY ^ 2) * q11EdgeS004G019082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082F01LogY ^ 2) * q11EdgeS004G019082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082F01LogY ^ 2) * q11EdgeS004G019082F01LogH6)) = q11EdgeS004G019082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F01LogY ^ 2) 5 0 q11EdgeS004G019082F01LogH6 q11EdgeS004G019082F01LogH5 q11EdgeS004G019082F01LogH6_exact hBridge32
theorem q11EdgeS004G019082F01LogH4_exact : hsum (q11EdgeS004G019082F01LogY ^ 2) 4 2 = q11EdgeS004G019082F01LogH4 := by
  have hBridge1 : q11EdgeS004G019082F01LogY = N3.frac (-178444313735) (2020578941817) := rfl
  have hInt2 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178444313735 : Int) * (-178444313735 : Int) * (4082739260114307471261489 : Int) = (31842373104355109650225 : Int) * 2020578941817 * 2020578941817 := rfl
  have hBridge6 : (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) = N3.frac (31842373104355109650225) (4082739260114307471261489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F01LogY ^ 2) = (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) := pow_two q11EdgeS004G019082F01LogY
  have hBridge8 : (q11EdgeS004G019082F01LogY ^ 2) = N3.frac (31842373104355109650225) (4082739260114307471261489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F01LogH4 = N3.frac (5021857024355175352303156) (44910131861257382183876379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44910131861257382183876379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31842373104355109650225 : Int) * (1 : Int) * (44910131861257382183876379 : Int) = (31842373104355109650225 : Int) * 4082739260114307471261489 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G019082F01LogY ^ 2) * q11EdgeS004G019082F01LogH5) = N3.frac (31842373104355109650225) (44910131861257382183876379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44910131861257382183876379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44910131861257382183876379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44910131861257382183876379 + (31842373104355109650225 : Int) * 9) * (44910131861257382183876379 : Int) = (5021857024355175352303156 : Int) * 9 * 44910131861257382183876379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082F01LogY ^ 2) * q11EdgeS004G019082F01LogH5)) = N3.frac (5021857024355175352303156) (44910131861257382183876379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44910131861257382183876379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44910131861257382183876379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5021857024355175352303156 : Int) * 44910131861257382183876379 = (5021857024355175352303156 : Int) * 44910131861257382183876379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082F01LogY ^ 2) * q11EdgeS004G019082F01LogH5)) = q11EdgeS004G019082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F01LogY ^ 2) 4 1 q11EdgeS004G019082F01LogH5 q11EdgeS004G019082F01LogH4 q11EdgeS004G019082F01LogH5_exact hBridge32
theorem q11EdgeS004G019082F01LogH3_exact : hsum (q11EdgeS004G019082F01LogY ^ 2) 3 3 = q11EdgeS004G019082F01LogH3 := by
  have hBridge1 : q11EdgeS004G019082F01LogY = N3.frac (-178444313735) (2020578941817) := rfl
  have hInt2 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178444313735 : Int) * (-178444313735 : Int) * (4082739260114307471261489 : Int) = (31842373104355109650225 : Int) * 2020578941817 * 2020578941817 := rfl
  have hBridge6 : (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) = N3.frac (31842373104355109650225) (4082739260114307471261489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F01LogY ^ 2) = (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) := pow_two q11EdgeS004G019082F01LogY
  have hBridge8 : (q11EdgeS004G019082F01LogY ^ 2) = N3.frac (31842373104355109650225) (4082739260114307471261489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F01LogH3 = N3.frac (184475713442189658943326454490586925442134424739031) (1283494509688061655698118938664090662290050116278317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F01LogH4 = N3.frac (5021857024355175352303156) (44910131861257382183876379) := rfl
  have hInt19 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44910131861257382183876379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (183356358526865950814016991237727237470007159468331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31842373104355109650225 : Int) * (5021857024355175352303156 : Int) * (183356358526865950814016991237727237470007159468331 : Int) = (159907845046244018472780464694241138875323610100 : Int) * 4082739260114307471261489 * 44910131861257382183876379 := rfl
  have hBridge23 : ((q11EdgeS004G019082F01LogY ^ 2) * q11EdgeS004G019082F01LogH4) = N3.frac (159907845046244018472780464694241138875323610100) (183356358526865950814016991237727237470007159468331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (183356358526865950814016991237727237470007159468331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1283494509688061655698118938664090662290050116278317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 183356358526865950814016991237727237470007159468331 + (159907845046244018472780464694241138875323610100 : Int) * 7) * (1283494509688061655698118938664090662290050116278317 : Int) = (184475713442189658943326454490586925442134424739031 : Int) * 7 * 183356358526865950814016991237727237470007159468331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082F01LogY ^ 2) * q11EdgeS004G019082F01LogH4)) = N3.frac (184475713442189658943326454490586925442134424739031) (1283494509688061655698118938664090662290050116278317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1283494509688061655698118938664090662290050116278317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1283494509688061655698118938664090662290050116278317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (184475713442189658943326454490586925442134424739031 : Int) * 1283494509688061655698118938664090662290050116278317 = (184475713442189658943326454490586925442134424739031 : Int) * 1283494509688061655698118938664090662290050116278317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082F01LogY ^ 2) * q11EdgeS004G019082F01LogH4)) = q11EdgeS004G019082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F01LogY ^ 2) 3 2 q11EdgeS004G019082F01LogH4 q11EdgeS004G019082F01LogH3 q11EdgeS004G019082F01LogH4_exact hBridge32
theorem q11EdgeS004G019082F01LogH2_exact : hsum (q11EdgeS004G019082F01LogY ^ 2) 2 4 = q11EdgeS004G019082F01LogH2 := by
  have hBridge1 : q11EdgeS004G019082F01LogY = N3.frac (-178444313735) (2020578941817) := rfl
  have hInt2 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178444313735 : Int) * (-178444313735 : Int) * (4082739260114307471261489 : Int) = (31842373104355109650225 : Int) * 2020578941817 * 2020578941817 := rfl
  have hBridge6 : (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) = N3.frac (31842373104355109650225) (4082739260114307471261489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F01LogY ^ 2) = (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) := pow_two q11EdgeS004G019082F01LogY
  have hBridge8 : (q11EdgeS004G019082F01LogY ^ 2) = N3.frac (31842373104355109650225) (4082739260114307471261489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F01LogH2 = N3.frac (5269544147325204188604156794908702277934854943462031740284356927688384993888) (26200867124223063433998799608160805843768654311852375015360066316309039170065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F01LogH3 = N3.frac (184475713442189658943326454490586925442134424739031) (1283494509688061655698118938664090662290050116278317) := rfl
  have hInt19 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1283494509688061655698118938664090662290050116278317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5240173424844612686799759921632161168753730862370475003072013263261807834013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31842373104355109650225 : Int) * (184475713442189658943326454490586925442134424739031 : Int) * (5240173424844612686799759921632161168753730862370475003072013263261807834013 : Int) = (5874144496118300360879374655308221836224816218311347442468732885315431975 : Int) * 4082739260114307471261489 * 1283494509688061655698118938664090662290050116278317 := rfl
  have hBridge23 : ((q11EdgeS004G019082F01LogY ^ 2) * q11EdgeS004G019082F01LogH3) = N3.frac (5874144496118300360879374655308221836224816218311347442468732885315431975) (5240173424844612686799759921632161168753730862370475003072013263261807834013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5240173424844612686799759921632161168753730862370475003072013263261807834013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26200867124223063433998799608160805843768654311852375015360066316309039170065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5240173424844612686799759921632161168753730862370475003072013263261807834013 + (5874144496118300360879374655308221836224816218311347442468732885315431975 : Int) * 5) * (26200867124223063433998799608160805843768654311852375015360066316309039170065 : Int) = (5269544147325204188604156794908702277934854943462031740284356927688384993888 : Int) * 5 * 5240173424844612686799759921632161168753730862370475003072013263261807834013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082F01LogY ^ 2) * q11EdgeS004G019082F01LogH3)) = N3.frac (5269544147325204188604156794908702277934854943462031740284356927688384993888) (26200867124223063433998799608160805843768654311852375015360066316309039170065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26200867124223063433998799608160805843768654311852375015360066316309039170065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26200867124223063433998799608160805843768654311852375015360066316309039170065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5269544147325204188604156794908702277934854943462031740284356927688384993888 : Int) * 26200867124223063433998799608160805843768654311852375015360066316309039170065 = (5269544147325204188604156794908702277934854943462031740284356927688384993888 : Int) * 26200867124223063433998799608160805843768654311852375015360066316309039170065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082F01LogY ^ 2) * q11EdgeS004G019082F01LogH3)) = q11EdgeS004G019082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F01LogY ^ 2) 2 3 q11EdgeS004G019082F01LogH3 q11EdgeS004G019082F01LogH2 q11EdgeS004G019082F01LogH3_exact hBridge32
theorem q11EdgeS004G019082F01LogH1_exact : hsum (q11EdgeS004G019082F01LogY ^ 2) 1 5 = q11EdgeS004G019082F01LogH1 := by
  have hBridge1 : q11EdgeS004G019082F01LogY = N3.frac (-178444313735) (2020578941817) := rfl
  have hInt2 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178444313735 : Int) * (-178444313735 : Int) * (4082739260114307471261489 : Int) = (31842373104355109650225 : Int) * 2020578941817 * 2020578941817 := rfl
  have hBridge6 : (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) = N3.frac (31842373104355109650225) (4082739260114307471261489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F01LogY ^ 2) = (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) := pow_two q11EdgeS004G019082F01LogY
  have hBridge8 : (q11EdgeS004G019082F01LogY ^ 2) = N3.frac (31842373104355109650225) (4082739260114307471261489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F01LogH1 = N3.frac (7164979548639383521960806313456153742928793895770482705587663950017594421710858250377292234565640079) (21394261771420750589057107543513936249225855220885910348439191549299970707580650590971080679831225357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F01LogH2 = N3.frac (5269544147325204188604156794908702277934854943462031740284356927688384993888) (26200867124223063433998799608160805843768654311852375015360066316309039170065) := rfl
  have hInt19 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26200867124223063433998799608160805843768654311852375015360066316309039170065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21394261771420750589057107543513936249225855220885910348439191549299970707580650590971080679831225357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31842373104355109650225 : Int) * (5269544147325204188604156794908702277934854943462031740284356927688384993888 : Int) * (21394261771420750589057107543513936249225855220885910348439191549299970707580650590971080679831225357 : Int) = (33558958165799992275103798951508326520175488808512589441266766917604185850641386720265341288564960 : Int) * 4082739260114307471261489 * 26200867124223063433998799608160805843768654311852375015360066316309039170065 := rfl
  have hBridge23 : ((q11EdgeS004G019082F01LogY ^ 2) * q11EdgeS004G019082F01LogH2) = N3.frac (33558958165799992275103798951508326520175488808512589441266766917604185850641386720265341288564960) (21394261771420750589057107543513936249225855220885910348439191549299970707580650590971080679831225357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21394261771420750589057107543513936249225855220885910348439191549299970707580650590971080679831225357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21394261771420750589057107543513936249225855220885910348439191549299970707580650590971080679831225357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21394261771420750589057107543513936249225855220885910348439191549299970707580650590971080679831225357 + (33558958165799992275103798951508326520175488808512589441266766917604185850641386720265341288564960 : Int) * 3) * (21394261771420750589057107543513936249225855220885910348439191549299970707580650590971080679831225357 : Int) = (7164979548639383521960806313456153742928793895770482705587663950017594421710858250377292234565640079 : Int) * 3 * 21394261771420750589057107543513936249225855220885910348439191549299970707580650590971080679831225357 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082F01LogY ^ 2) * q11EdgeS004G019082F01LogH2)) = N3.frac (7164979548639383521960806313456153742928793895770482705587663950017594421710858250377292234565640079) (21394261771420750589057107543513936249225855220885910348439191549299970707580650590971080679831225357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21394261771420750589057107543513936249225855220885910348439191549299970707580650590971080679831225357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21394261771420750589057107543513936249225855220885910348439191549299970707580650590971080679831225357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7164979548639383521960806313456153742928793895770482705587663950017594421710858250377292234565640079 : Int) * 21394261771420750589057107543513936249225855220885910348439191549299970707580650590971080679831225357 = (7164979548639383521960806313456153742928793895770482705587663950017594421710858250377292234565640079 : Int) * 21394261771420750589057107543513936249225855220885910348439191549299970707580650590971080679831225357 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082F01LogY ^ 2) * q11EdgeS004G019082F01LogH2)) = q11EdgeS004G019082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F01LogY ^ 2) 1 4 q11EdgeS004G019082F01LogH2 q11EdgeS004G019082F01LogH1 q11EdgeS004G019082F01LogH2_exact hBridge32
theorem q11EdgeS004G019082F01LogH0_exact : hsum (q11EdgeS004G019082F01LogY ^ 2) 0 6 = q11EdgeS004G019082F01LogH0 := by
  have hBridge1 : q11EdgeS004G019082F01LogY = N3.frac (-178444313735) (2020578941817) := rfl
  have hInt2 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178444313735 : Int) * (-178444313735 : Int) * (4082739260114307471261489 : Int) = (31842373104355109650225 : Int) * 2020578941817 * 2020578941817 := rfl
  have hBridge6 : (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) = N3.frac (31842373104355109650225) (4082739260114307471261489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F01LogY ^ 2) = (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) := pow_two q11EdgeS004G019082F01LogY
  have hBridge8 : (q11EdgeS004G019082F01LogY ^ 2) = N3.frac (31842373104355109650225) (4082739260114307471261489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F01LogH0 = N3.frac (87575342427415017490245241725205317524270853361137393720827311460600955815016600871346617396239207380456114061597386365744348) (87347192475342168371209029543050424770507598217737027054398401508304264519077569015092357354117550347962320813278129434376573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F01LogH1 = N3.frac (7164979548639383521960806313456153742928793895770482705587663950017594421710858250377292234565640079) (21394261771420750589057107543513936249225855220885910348439191549299970707580650590971080679831225357) := rfl
  have hInt19 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21394261771420750589057107543513936249225855220885910348439191549299970707580650590971080679831225357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87347192475342168371209029543050424770507598217737027054398401508304264519077569015092357354117550347962320813278129434376573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31842373104355109650225 : Int) * (7164979548639383521960806313456153742928793895770482705587663950017594421710858250377292234565640079 : Int) * (87347192475342168371209029543050424770507598217737027054398401508304264519077569015092357354117550347962320813278129434376573 : Int) = (228149952072849119036212182154892753763255143400366666428909952296691295939031856254260042121657032493793248319256931367775 : Int) * 4082739260114307471261489 * 21394261771420750589057107543513936249225855220885910348439191549299970707580650590971080679831225357 := rfl
  have hBridge23 : ((q11EdgeS004G019082F01LogY ^ 2) * q11EdgeS004G019082F01LogH1) = N3.frac (228149952072849119036212182154892753763255143400366666428909952296691295939031856254260042121657032493793248319256931367775) (87347192475342168371209029543050424770507598217737027054398401508304264519077569015092357354117550347962320813278129434376573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87347192475342168371209029543050424770507598217737027054398401508304264519077569015092357354117550347962320813278129434376573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87347192475342168371209029543050424770507598217737027054398401508304264519077569015092357354117550347962320813278129434376573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 87347192475342168371209029543050424770507598217737027054398401508304264519077569015092357354117550347962320813278129434376573 + (228149952072849119036212182154892753763255143400366666428909952296691295939031856254260042121657032493793248319256931367775 : Int) * 1) * (87347192475342168371209029543050424770507598217737027054398401508304264519077569015092357354117550347962320813278129434376573 : Int) = (87575342427415017490245241725205317524270853361137393720827311460600955815016600871346617396239207380456114061597386365744348 : Int) * 1 * 87347192475342168371209029543050424770507598217737027054398401508304264519077569015092357354117550347962320813278129434376573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082F01LogY ^ 2) * q11EdgeS004G019082F01LogH1)) = N3.frac (87575342427415017490245241725205317524270853361137393720827311460600955815016600871346617396239207380456114061597386365744348) (87347192475342168371209029543050424770507598217737027054398401508304264519077569015092357354117550347962320813278129434376573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87347192475342168371209029543050424770507598217737027054398401508304264519077569015092357354117550347962320813278129434376573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87347192475342168371209029543050424770507598217737027054398401508304264519077569015092357354117550347962320813278129434376573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87575342427415017490245241725205317524270853361137393720827311460600955815016600871346617396239207380456114061597386365744348 : Int) * 87347192475342168371209029543050424770507598217737027054398401508304264519077569015092357354117550347962320813278129434376573 = (87575342427415017490245241725205317524270853361137393720827311460600955815016600871346617396239207380456114061597386365744348 : Int) * 87347192475342168371209029543050424770507598217737027054398401508304264519077569015092357354117550347962320813278129434376573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082F01LogY ^ 2) * q11EdgeS004G019082F01LogH1)) = q11EdgeS004G019082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F01LogY ^ 2) 0 5 q11EdgeS004G019082F01LogH1 q11EdgeS004G019082F01LogH0 q11EdgeS004G019082F01LogH1_exact hBridge32
theorem q11EdgeS004G019082F01LogP0_exact : (q11EdgeS004G019082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G019082F01LogP0 := by
  have hBridge1 : q11EdgeS004G019082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G019082F01LogP1_exact : (q11EdgeS004G019082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G019082F01LogP1 := by
  have hBridge1 : q11EdgeS004G019082F01LogP1 = N3.frac (31842373104355109650225) (4082739260114307471261489) := rfl
  have hBridge2 : q11EdgeS004G019082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082F01LogY = N3.frac (-178444313735) (2020578941817) := rfl
  have hInt4 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178444313735 : Int) * (-178444313735 : Int) * (4082739260114307471261489 : Int) = (31842373104355109650225 : Int) * 2020578941817 * 2020578941817 := rfl
  have hBridge8 : (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) = N3.frac (31842373104355109650225) (4082739260114307471261489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F01LogY ^ 2) = (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) := pow_two q11EdgeS004G019082F01LogY
  have hBridge10 : (q11EdgeS004G019082F01LogY ^ 2) = N3.frac (31842373104355109650225) (4082739260114307471261489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31842373104355109650225 : Int) * (4082739260114307471261489 : Int) = (31842373104355109650225 : Int) * 1 * 4082739260114307471261489 := rfl
  have hBridge15 : (q11EdgeS004G019082F01LogP0 * (q11EdgeS004G019082F01LogY ^ 2)) = N3.frac (31842373104355109650225) (4082739260114307471261489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31842373104355109650225 : Int) * 4082739260114307471261489 = (31842373104355109650225 : Int) * 4082739260114307471261489 := rfl
  have hBridge19 : (q11EdgeS004G019082F01LogP0 * (q11EdgeS004G019082F01LogY ^ 2)) = q11EdgeS004G019082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F01LogY ^ 2) 0 q11EdgeS004G019082F01LogP0 q11EdgeS004G019082F01LogP1 q11EdgeS004G019082F01LogP0_exact hBridge19
theorem q11EdgeS004G019082F01LogP2_exact : (q11EdgeS004G019082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G019082F01LogP2 := by
  have hBridge1 : q11EdgeS004G019082F01LogP2 = N3.frac (1013936724916957662766716877960482921842550625) (16668759866078722801274271930702476133637014497121) := rfl
  have hBridge2 : q11EdgeS004G019082F01LogP1 = N3.frac (31842373104355109650225) (4082739260114307471261489) := rfl
  have hBridge3 : q11EdgeS004G019082F01LogY = N3.frac (-178444313735) (2020578941817) := rfl
  have hInt4 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178444313735 : Int) * (-178444313735 : Int) * (4082739260114307471261489 : Int) = (31842373104355109650225 : Int) * 2020578941817 * 2020578941817 := rfl
  have hBridge8 : (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) = N3.frac (31842373104355109650225) (4082739260114307471261489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F01LogY ^ 2) = (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) := pow_two q11EdgeS004G019082F01LogY
  have hBridge10 : (q11EdgeS004G019082F01LogY ^ 2) = N3.frac (31842373104355109650225) (4082739260114307471261489) := hBridge9.trans hBridge8
  have hInt11 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16668759866078722801274271930702476133637014497121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31842373104355109650225 : Int) * (31842373104355109650225 : Int) * (16668759866078722801274271930702476133637014497121 : Int) = (1013936724916957662766716877960482921842550625 : Int) * 4082739260114307471261489 * 4082739260114307471261489 := rfl
  have hBridge15 : (q11EdgeS004G019082F01LogP1 * (q11EdgeS004G019082F01LogY ^ 2)) = N3.frac (1013936724916957662766716877960482921842550625) (16668759866078722801274271930702476133637014497121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16668759866078722801274271930702476133637014497121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16668759866078722801274271930702476133637014497121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013936724916957662766716877960482921842550625 : Int) * 16668759866078722801274271930702476133637014497121 = (1013936724916957662766716877960482921842550625 : Int) * 16668759866078722801274271930702476133637014497121 := rfl
  have hBridge19 : (q11EdgeS004G019082F01LogP1 * (q11EdgeS004G019082F01LogY ^ 2)) = q11EdgeS004G019082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F01LogY ^ 2) 1 q11EdgeS004G019082F01LogP1 q11EdgeS004G019082F01LogP2 q11EdgeS004G019082F01LogP1_exact hBridge19
theorem q11EdgeS004G019082F01LogP3_exact : (q11EdgeS004G019082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G019082F01LogP3 := by
  have hBridge1 : q11EdgeS004G019082F01LogP3 = N3.frac (32286151499013638030125150618947954101634719246005984164965605140625) (68054200322657307620776102878339755438360141069746428611324847574828673169) := rfl
  have hBridge2 : q11EdgeS004G019082F01LogP2 = N3.frac (1013936724916957662766716877960482921842550625) (16668759866078722801274271930702476133637014497121) := rfl
  have hBridge3 : q11EdgeS004G019082F01LogY = N3.frac (-178444313735) (2020578941817) := rfl
  have hInt4 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178444313735 : Int) * (-178444313735 : Int) * (4082739260114307471261489 : Int) = (31842373104355109650225 : Int) * 2020578941817 * 2020578941817 := rfl
  have hBridge8 : (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) = N3.frac (31842373104355109650225) (4082739260114307471261489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F01LogY ^ 2) = (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) := pow_two q11EdgeS004G019082F01LogY
  have hBridge10 : (q11EdgeS004G019082F01LogY ^ 2) = N3.frac (31842373104355109650225) (4082739260114307471261489) := hBridge9.trans hBridge8
  have hInt11 : (16668759866078722801274271930702476133637014497121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (68054200322657307620776102878339755438360141069746428611324847574828673169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1013936724916957662766716877960482921842550625 : Int) * (31842373104355109650225 : Int) * (68054200322657307620776102878339755438360141069746428611324847574828673169 : Int) = (32286151499013638030125150618947954101634719246005984164965605140625 : Int) * 16668759866078722801274271930702476133637014497121 * 4082739260114307471261489 := rfl
  have hBridge15 : (q11EdgeS004G019082F01LogP2 * (q11EdgeS004G019082F01LogY ^ 2)) = N3.frac (32286151499013638030125150618947954101634719246005984164965605140625) (68054200322657307620776102878339755438360141069746428611324847574828673169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68054200322657307620776102878339755438360141069746428611324847574828673169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (68054200322657307620776102878339755438360141069746428611324847574828673169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32286151499013638030125150618947954101634719246005984164965605140625 : Int) * 68054200322657307620776102878339755438360141069746428611324847574828673169 = (32286151499013638030125150618947954101634719246005984164965605140625 : Int) * 68054200322657307620776102878339755438360141069746428611324847574828673169 := rfl
  have hBridge19 : (q11EdgeS004G019082F01LogP2 * (q11EdgeS004G019082F01LogY ^ 2)) = q11EdgeS004G019082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F01LogY ^ 2) 2 q11EdgeS004G019082F01LogP2 q11EdgeS004G019082F01LogP3 q11EdgeS004G019082F01LogP2_exact hBridge19
theorem q11EdgeS004G019082F01LogP4_exact : (q11EdgeS004G019082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G019082F01LogP4 := by
  have hBridge1 : q11EdgeS004G019082F01LogP4 = N3.frac (1028067682135326274105574730256119786710989916790122968849715944979999462490642805687890625) (277847555472996760896845552513168003236699418453063770758950539601298320877670786895728320517288641) := rfl
  have hBridge2 : q11EdgeS004G019082F01LogP3 = N3.frac (32286151499013638030125150618947954101634719246005984164965605140625) (68054200322657307620776102878339755438360141069746428611324847574828673169) := rfl
  have hBridge3 : q11EdgeS004G019082F01LogY = N3.frac (-178444313735) (2020578941817) := rfl
  have hInt4 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178444313735 : Int) * (-178444313735 : Int) * (4082739260114307471261489 : Int) = (31842373104355109650225 : Int) * 2020578941817 * 2020578941817 := rfl
  have hBridge8 : (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) = N3.frac (31842373104355109650225) (4082739260114307471261489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F01LogY ^ 2) = (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) := pow_two q11EdgeS004G019082F01LogY
  have hBridge10 : (q11EdgeS004G019082F01LogY ^ 2) = N3.frac (31842373104355109650225) (4082739260114307471261489) := hBridge9.trans hBridge8
  have hInt11 : (68054200322657307620776102878339755438360141069746428611324847574828673169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (277847555472996760896845552513168003236699418453063770758950539601298320877670786895728320517288641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32286151499013638030125150618947954101634719246005984164965605140625 : Int) * (31842373104355109650225 : Int) * (277847555472996760896845552513168003236699418453063770758950539601298320877670786895728320517288641 : Int) = (1028067682135326274105574730256119786710989916790122968849715944979999462490642805687890625 : Int) * 68054200322657307620776102878339755438360141069746428611324847574828673169 * 4082739260114307471261489 := rfl
  have hBridge15 : (q11EdgeS004G019082F01LogP3 * (q11EdgeS004G019082F01LogY ^ 2)) = N3.frac (1028067682135326274105574730256119786710989916790122968849715944979999462490642805687890625) (277847555472996760896845552513168003236699418453063770758950539601298320877670786895728320517288641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (277847555472996760896845552513168003236699418453063770758950539601298320877670786895728320517288641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (277847555472996760896845552513168003236699418453063770758950539601298320877670786895728320517288641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1028067682135326274105574730256119786710989916790122968849715944979999462490642805687890625 : Int) * 277847555472996760896845552513168003236699418453063770758950539601298320877670786895728320517288641 = (1028067682135326274105574730256119786710989916790122968849715944979999462490642805687890625 : Int) * 277847555472996760896845552513168003236699418453063770758950539601298320877670786895728320517288641 := rfl
  have hBridge19 : (q11EdgeS004G019082F01LogP3 * (q11EdgeS004G019082F01LogY ^ 2)) = q11EdgeS004G019082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F01LogY ^ 2) 3 q11EdgeS004G019082F01LogP3 q11EdgeS004G019082F01LogP4 q11EdgeS004G019082F01LogP3_exact hBridge19
theorem q11EdgeS004G019082F01LogP5_exact : (q11EdgeS004G019082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G019082F01LogP5 := by
  have hBridge1 : q11EdgeS004G019082F01LogP5 = N3.frac (32736114711082611393854586641483406844952091369737650868667667246674039902158954281252926830056989480361806640625) (1134379123056391797028688695364291230785812963866714637070109110497457980767241156040160485118409744778731439133482200446449) := rfl
  have hBridge2 : q11EdgeS004G019082F01LogP4 = N3.frac (1028067682135326274105574730256119786710989916790122968849715944979999462490642805687890625) (277847555472996760896845552513168003236699418453063770758950539601298320877670786895728320517288641) := rfl
  have hBridge3 : q11EdgeS004G019082F01LogY = N3.frac (-178444313735) (2020578941817) := rfl
  have hInt4 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178444313735 : Int) * (-178444313735 : Int) * (4082739260114307471261489 : Int) = (31842373104355109650225 : Int) * 2020578941817 * 2020578941817 := rfl
  have hBridge8 : (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) = N3.frac (31842373104355109650225) (4082739260114307471261489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F01LogY ^ 2) = (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) := pow_two q11EdgeS004G019082F01LogY
  have hBridge10 : (q11EdgeS004G019082F01LogY ^ 2) = N3.frac (31842373104355109650225) (4082739260114307471261489) := hBridge9.trans hBridge8
  have hInt11 : (277847555472996760896845552513168003236699418453063770758950539601298320877670786895728320517288641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1134379123056391797028688695364291230785812963866714637070109110497457980767241156040160485118409744778731439133482200446449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1028067682135326274105574730256119786710989916790122968849715944979999462490642805687890625 : Int) * (31842373104355109650225 : Int) * (1134379123056391797028688695364291230785812963866714637070109110497457980767241156040160485118409744778731439133482200446449 : Int) = (32736114711082611393854586641483406844952091369737650868667667246674039902158954281252926830056989480361806640625 : Int) * 277847555472996760896845552513168003236699418453063770758950539601298320877670786895728320517288641 * 4082739260114307471261489 := rfl
  have hBridge15 : (q11EdgeS004G019082F01LogP4 * (q11EdgeS004G019082F01LogY ^ 2)) = N3.frac (32736114711082611393854586641483406844952091369737650868667667246674039902158954281252926830056989480361806640625) (1134379123056391797028688695364291230785812963866714637070109110497457980767241156040160485118409744778731439133482200446449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1134379123056391797028688695364291230785812963866714637070109110497457980767241156040160485118409744778731439133482200446449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1134379123056391797028688695364291230785812963866714637070109110497457980767241156040160485118409744778731439133482200446449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32736114711082611393854586641483406844952091369737650868667667246674039902158954281252926830056989480361806640625 : Int) * 1134379123056391797028688695364291230785812963866714637070109110497457980767241156040160485118409744778731439133482200446449 = (32736114711082611393854586641483406844952091369737650868667667246674039902158954281252926830056989480361806640625 : Int) * 1134379123056391797028688695364291230785812963866714637070109110497457980767241156040160485118409744778731439133482200446449 := rfl
  have hBridge19 : (q11EdgeS004G019082F01LogP4 * (q11EdgeS004G019082F01LogY ^ 2)) = q11EdgeS004G019082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F01LogY ^ 2) 4 q11EdgeS004G019082F01LogP4 q11EdgeS004G019082F01LogP5 q11EdgeS004G019082F01LogP4_exact hBridge19
theorem q11EdgeS004G019082F01LogP6_exact : (q11EdgeS004G019082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G019082F01LogP6 := by
  have hBridge1 : q11EdgeS004G019082F01LogP6 = N3.frac (1042395578617260586014537263622960226758761102480137001529795342199900924363262184442377208191854153738062783513473879412601426025390625) (4631374181556369992679380282094359363829575571156314028208355815262360194126590124558089115420489455914510938107108251421891346931863783233020502561) := rfl
  have hBridge2 : q11EdgeS004G019082F01LogP5 = N3.frac (32736114711082611393854586641483406844952091369737650868667667246674039902158954281252926830056989480361806640625) (1134379123056391797028688695364291230785812963866714637070109110497457980767241156040160485118409744778731439133482200446449) := rfl
  have hBridge3 : q11EdgeS004G019082F01LogY = N3.frac (-178444313735) (2020578941817) := rfl
  have hInt4 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178444313735 : Int) * (-178444313735 : Int) * (4082739260114307471261489 : Int) = (31842373104355109650225 : Int) * 2020578941817 * 2020578941817 := rfl
  have hBridge8 : (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) = N3.frac (31842373104355109650225) (4082739260114307471261489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F01LogY ^ 2) = (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) := pow_two q11EdgeS004G019082F01LogY
  have hBridge10 : (q11EdgeS004G019082F01LogY ^ 2) = N3.frac (31842373104355109650225) (4082739260114307471261489) := hBridge9.trans hBridge8
  have hInt11 : (1134379123056391797028688695364291230785812963866714637070109110497457980767241156040160485118409744778731439133482200446449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4631374181556369992679380282094359363829575571156314028208355815262360194126590124558089115420489455914510938107108251421891346931863783233020502561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32736114711082611393854586641483406844952091369737650868667667246674039902158954281252926830056989480361806640625 : Int) * (31842373104355109650225 : Int) * (4631374181556369992679380282094359363829575571156314028208355815262360194126590124558089115420489455914510938107108251421891346931863783233020502561 : Int) = (1042395578617260586014537263622960226758761102480137001529795342199900924363262184442377208191854153738062783513473879412601426025390625 : Int) * 1134379123056391797028688695364291230785812963866714637070109110497457980767241156040160485118409744778731439133482200446449 * 4082739260114307471261489 := rfl
  have hBridge15 : (q11EdgeS004G019082F01LogP5 * (q11EdgeS004G019082F01LogY ^ 2)) = N3.frac (1042395578617260586014537263622960226758761102480137001529795342199900924363262184442377208191854153738062783513473879412601426025390625) (4631374181556369992679380282094359363829575571156314028208355815262360194126590124558089115420489455914510938107108251421891346931863783233020502561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4631374181556369992679380282094359363829575571156314028208355815262360194126590124558089115420489455914510938107108251421891346931863783233020502561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4631374181556369992679380282094359363829575571156314028208355815262360194126590124558089115420489455914510938107108251421891346931863783233020502561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1042395578617260586014537263622960226758761102480137001529795342199900924363262184442377208191854153738062783513473879412601426025390625 : Int) * 4631374181556369992679380282094359363829575571156314028208355815262360194126590124558089115420489455914510938107108251421891346931863783233020502561 = (1042395578617260586014537263622960226758761102480137001529795342199900924363262184442377208191854153738062783513473879412601426025390625 : Int) * 4631374181556369992679380282094359363829575571156314028208355815262360194126590124558089115420489455914510938107108251421891346931863783233020502561 := rfl
  have hBridge19 : (q11EdgeS004G019082F01LogP5 * (q11EdgeS004G019082F01LogY ^ 2)) = q11EdgeS004G019082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F01LogY ^ 2) 5 q11EdgeS004G019082F01LogP5 q11EdgeS004G019082F01LogP6 q11EdgeS004G019082F01LogP5_exact hBridge19
def q11EdgeS004G019082F01LogPositive : QI := ⟨((1426891466935 : Rat) / 549755813888), ((178361433367 : Rat) / 68719476736)⟩
theorem q11EdgeS004G019082F01LogPositive_exact : logPos q11EdgeS004G019082F01LogArgument q11EdgeS004G019082F01LogK = q11EdgeS004G019082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G019082F01LogArgument q11EdgeS004G019082F01LogK q11EdgeS004G019082F01LogDown q11EdgeS004G019082F01LogUp q11EdgeS004G019082F01LogY q11EdgeS004G019082F01LogH0 q11EdgeS004G019082F01LogP6 q11EdgeS004G019082F01LogPositive
    q11EdgeS004G019082F01LogDown_exact q11EdgeS004G019082F01LogUp_exact q11EdgeS004G019082F01LogY_exact q11EdgeS004G019082F01LogH0_exact q11EdgeS004G019082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F01LogDown = N3.frac (921067314041) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G019082F01LogUp = N3.frac (460533657021) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G019082F01LogY = N3.frac (-178444313735) (2020578941817) := rfl
  have hBridge7 : q11EdgeS004G019082F01LogH0 = N3.frac (87575342427415017490245241725205317524270853361137393720827311460600955815016600871346617396239207380456114061597386365744348) (87347192475342168371209029543050424770507598217737027054398401508304264519077569015092357354117550347962320813278129434376573) := rfl
  have hBridge8 : q11EdgeS004G019082F01LogP6 = N3.frac (1042395578617260586014537263622960226758761102480137001529795342199900924363262184442377208191854153738062783513473879412601426025390625) (4631374181556369992679380282094359363829575571156314028208355815262360194126590124558089115420489455914510938107108251421891346931863783233020502561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (921067314041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 921067314040 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G019082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2020578941817 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2020578941816 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-178444313735 : Int) * 1 < (0 : Int) * 2020578941817 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178444313734 rfl
  have hBridge16 : q11EdgeS004G019082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G019082F01LogY) = N3.frac (178444313735) (2020578941817) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-178444313735) (2020578941817))
  have hInt18 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (87347192475342168371209029543050424770507598217737027054398401508304264519077569015092357354117550347962320813278129434376573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176491897742512703432495787363012318329064607876753277285955822615185727540026212809456102325106857829913926331080997615421776615434853141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-178444313735 : Int) * (87575342427415017490245241725205317524270853361137393720827311460600955815016600871346617396239207380456114061597386365744348 : Int) * (176491897742512703432495787363012318329064607876753277285955822615185727540026212809456102325106857829913926331080997615421776615434853141 : Int) = (-15627321879567701846079834216503450337591281634290980341559527770032038051095694950119850166585517930905838325006629127904895891315019780 : Int) * 2020578941817 * 87347192475342168371209029543050424770507598217737027054398401508304264519077569015092357354117550347962320813278129434376573 := rfl
  have hBridge22 : (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogH0) = N3.frac (-15627321879567701846079834216503450337591281634290980341559527770032038051095694950119850166585517930905838325006629127904895891315019780) (176491897742512703432495787363012318329064607876753277285955822615185727540026212809456102325106857829913926331080997615421776615434853141) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (176491897742512703432495787363012318329064607876753277285955822615185727540026212809456102325106857829913926331080997615421776615434853141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176491897742512703432495787363012318329064607876753277285955822615185727540026212809456102325106857829913926331080997615421776615434853141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15627321879567701846079834216503450337591281634290980341559527770032038051095694950119850166585517930905838325006629127904895891315019780 : Int) * (176491897742512703432495787363012318329064607876753277285955822615185727540026212809456102325106857829913926331080997615421776615434853141 : Int) = (-31254643759135403692159668433006900675182563268581960683119055540064076102191389900239700333171035861811676650013258255809791782630039560 : Int) * 1 * 176491897742512703432495787363012318329064607876753277285955822615185727540026212809456102325106857829913926331080997615421776615434853141 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogH0)) = N3.frac (-31254643759135403692159668433006900675182563268581960683119055540064076102191389900239700333171035861811676650013258255809791782630039560) (176491897742512703432495787363012318329064607876753277285955822615185727540026212809456102325106857829913926331080997615421776615434853141) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4631374181556369992679380282094359363829575571156314028208355815262360194126590124558089115420489455914510938107108251421891346931863783233020502561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9358057142927744517943834246949555595911289112295258386215392281600238099278208172422065929583918161831948583335532771663914403412334152724562834197370918493337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178444313735 : Int) * (1042395578617260586014537263622960226758761102480137001529795342199900924363262184442377208191854153738062783513473879412601426025390625 : Int) * (9358057142927744517943834246949555595911289112295258386215392281600238099278208172422065929583918161831948583335532771663914403412334152724562834197370918493337 : Int) = (186009563666755305497028040740783917453167108330880053706764974993860805632994462348696994567800634680997798352405718537629806378183198763427734375 : Int) * 2020578941817 * 4631374181556369992679380282094359363829575571156314028208355815262360194126590124558089115420489455914510938107108251421891346931863783233020502561 := rfl
  have hBridge32 : ((-q11EdgeS004G019082F01LogY) * q11EdgeS004G019082F01LogP6) = N3.frac (186009563666755305497028040740783917453167108330880053706764974993860805632994462348696994567800634680997798352405718537629806378183198763427734375) (9358057142927744517943834246949555595911289112295258386215392281600238099278208172422065929583918161831948583335532771663914403412334152724562834197370918493337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2020578941817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-178444313735 : Int) * (-178444313735 : Int) * (4082739260114307471261489 : Int) = (31842373104355109650225 : Int) * 2020578941817 * 2020578941817 := rfl
  have hBridge37 : (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) = N3.frac (31842373104355109650225) (4082739260114307471261489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G019082F01LogY ^ 2) = (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogY) := pow_two q11EdgeS004G019082F01LogY
  have hBridge39 : (q11EdgeS004G019082F01LogY ^ 2) = N3.frac (31842373104355109650225) (4082739260114307471261489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4082739260114307471261489 - (31842373104355109650225 : Int) * 1) * (4082739260114307471261489 : Int) = (4050896887009952361611264 : Int) * 1 * 4082739260114307471261489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G019082F01LogY ^ 2)) = N3.frac (4050896887009952361611264) (4082739260114307471261489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9358057142927744517943834246949555595911289112295258386215392281600238099278208172422065929583918161831948583335532771663914403412334152724562834197370918493337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4082739260114307471261489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (9285071157761344793252507980815142358696596146440748833061512873299204032238482412542858707146726579432489316842551206798510752686040965645589802058420597030912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4050896887009952361611264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (186009563666755305497028040740783917453167108330880053706764974993860805632994462348696994567800634680997798352405718537629806378183198763427734375 : Int) * 4082739260114307471261489 * (9285071157761344793252507980815142358696596146440748833061512873299204032238482412542858707146726579432489316842551206798510752686040965645589802058420597030912 : Int) = (186009563666755305497028040740783917453167108330880053706764974993860805632994462348696994567800634680997798352405718537629806378183198763427734375 : Int) * 9358057142927744517943834246949555595911289112295258386215392281600238099278208172422065929583918161831948583335532771663914403412334152724562834197370918493337 * (4050896887009952361611264 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G019082F01LogY) * q11EdgeS004G019082F01LogP6) / ((1 : Rat) - (q11EdgeS004G019082F01LogY ^ 2))) = N3.frac (186009563666755305497028040740783917453167108330880053706764974993860805632994462348696994567800634680997798352405718537629806378183198763427734375) (9285071157761344793252507980815142358696596146440748833061512873299204032238482412542858707146726579432489316842551206798510752686040965645589802058420597030912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9285071157761344793252507980815142358696596146440748833061512873299204032238482412542858707146726579432489316842551206798510752686040965645589802058420597030912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4642535578880672396626253990407571179348298073220374416530756436649602016119241206271429353573363289716244658421275603399255376343020482822794901029210298515456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (186009563666755305497028040740783917453167108330880053706764974993860805632994462348696994567800634680997798352405718537629806378183198763427734375 : Int) * (4642535578880672396626253990407571179348298073220374416530756436649602016119241206271429353573363289716244658421275603399255376343020482822794901029210298515456 : Int) = (186009563666755305497028040740783917453167108330880053706764974993860805632994462348696994567800634680997798352405718537629806378183198763427734375 : Int) * 1 * 9285071157761344793252507980815142358696596146440748833061512873299204032238482412542858707146726579432489316842551206798510752686040965645589802058420597030912 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G019082F01LogY) * q11EdgeS004G019082F01LogP6) / ((1 : Rat) - (q11EdgeS004G019082F01LogY ^ 2)))) = N3.frac (186009563666755305497028040740783917453167108330880053706764974993860805632994462348696994567800634680997798352405718537629806378183198763427734375) (4642535578880672396626253990407571179348298073220374416530756436649602016119241206271429353573363289716244658421275603399255376343020482822794901029210298515456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G019082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G019082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G019082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G019082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((460533657021 : Int) * 1099511627776 - (921067314041 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G019082F01LogUp - q11EdgeS004G019082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (921067314041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (921067314041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (921067314041 : Int) = (1 : Int) * 1099511627776 * (921067314041 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G019082F01LogUp - q11EdgeS004G019082F01LogDown) / q11EdgeS004G019082F01LogDown) = N3.frac (1) (921067314041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (176491897742512703432495787363012318329064607876753277285955822615185727540026212809456102325106857829913926331080997615421776615434853141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4642535578880672396626253990407571179348298073220374416530756436649602016119241206271429353573363289716244658421275603399255376343020482822794901029210298515456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (51067891367687396362888793894483282972831278805424118581838320803145622177311653268985722889306996186878691242634031637391809139773225311050743911321313283670016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31254643759135403692159668433006900675182563268581960683119055540064076102191389900239700333171035861811676650013258255809791782630039560 : Int) * 4642535578880672396626253990407571179348298073220374416530756436649602016119241206271429353573363289716244658421275603399255376343020482822794901029210298515456 - (186009563666755305497028040740783917453167108330880053706764974993860805632994462348696994567800634680997798352405718537629806378183198763427734375 : Int) * 176491897742512703432495787363012318329064607876753277285955822615185727540026212809456102325106857829913926331080997615421776615434853141) * (51067891367687396362888793894483282972831278805424118581838320803145622177311653268985722889306996186878691242634031637391809139773225311050743911321313283670016 : Int) = (-9043524222036806258398909901962543828947085784336506279653956646464943037911935985949566628468997756326384501973309001657418642412196900436283869998038395192685 : Int) * 176491897742512703432495787363012318329064607876753277285955822615185727540026212809456102325106857829913926331080997615421776615434853141 * 4642535578880672396626253990407571179348298073220374416530756436649602016119241206271429353573363289716244658421275603399255376343020482822794901029210298515456 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F01LogY) * q11EdgeS004G019082F01LogP6) / ((1 : Rat) - (q11EdgeS004G019082F01LogY ^ 2))))) = N3.frac (-9043524222036806258398909901962543828947085784336506279653956646464943037911935985949566628468997756326384501973309001657418642412196900436283869998038395192685) (51067891367687396362888793894483282972831278805424118581838320803145622177311653268985722889306996186878691242634031637391809139773225311050743911321313283670016) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G019082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (51067891367687396362888793894483282972831278805424118581838320803145622177311653268985722889306996186878691242634031637391809139773225311050743911321313283670016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (24351068195193956548160931536904946791091575052940425196570549394200144852310015329830991215375421613158555623356834238716034479033100753331539111767441408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9043524222036806258398909901962543828947085784336506279653956646464943037911935985949566628468997756326384501973309001657418642412196900436283869998038395192685 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 51067891367687396362888793894483282972831278805424118581838320803145622177311653268985722889306996186878691242634031637391809139773225311050743911321313283670016) * (24351068195193956548160931536904946791091575052940425196570549394200144852310015329830991215375421613158555623356834238716034479033100753331539111767441408000000000000000000000 : Int) = (63203208662309430273117750431481466876471764387598701370835007355196848222458137140334309674853090772881597389209319065809786733670256527675823706709658902143634732983168415919 : Int) * 51067891367687396362888793894483282972831278805424118581838320803145622177311653268985722889306996186878691242634031637391809139773225311050743911321313283670016 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F01LogY) * q11EdgeS004G019082F01LogP6) / ((1 : Rat) - (q11EdgeS004G019082F01LogY ^ 2))))) + ((q11EdgeS004G019082F01LogK : Rat) * L2.lo)) = N3.frac (63203208662309430273117750431481466876471764387598701370835007355196848222458137140334309674853090772881597389209319065809786733670256527675823706709658902143634732983168415919) (24351068195193956548160931536904946791091575052940425196570549394200144852310015329830991215375421613158555623356834238716034479033100753331539111767441408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (176491897742512703432495787363012318329064607876753277285955822615185727540026212809456102325106857829913926331080997615421776615434853141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4642535578880672396626253990407571179348298073220374416530756436649602016119241206271429353573363289716244658421275603399255376343020482822794901029210298515456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (17022630455895798787629597964827760990943759601808039527279440267715207392437217756328574296435665395626230414211343879130603046591075103683581303773771094556672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31254643759135403692159668433006900675182563268581960683119055540064076102191389900239700333171035861811676650013258255809791782630039560 : Int) * 4642535578880672396626253990407571179348298073220374416530756436649602016119241206271429353573363289716244658421275603399255376343020482822794901029210298515456 + (186009563666755305497028040740783917453167108330880053706764974993860805632994462348696994567800634680997798352405718537629806378183198763427734375 : Int) * 176491897742512703432495787363012318329064607876753277285955822615185727540026212809456102325106857829913926331080997615421776615434853141) * (17022630455895798787629597964827760990943759601808039527279440267715207392437217756328574296435665395626230414211343879130603046591075103683581303773771094556672 : Int) = (-3014508074010904682666080428413869737350262846050845534423559095094464736154023682741880250099108807481964296003442350031221905534789681565321279875080995012145 : Int) * 176491897742512703432495787363012318329064607876753277285955822615185727540026212809456102325106857829913926331080997615421776615434853141 * 4642535578880672396626253990407571179348298073220374416530756436649602016119241206271429353573363289716244658421275603399255376343020482822794901029210298515456 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F01LogY) * q11EdgeS004G019082F01LogP6) / ((1 : Rat) - (q11EdgeS004G019082F01LogY ^ 2))))) = N3.frac (-3014508074010904682666080428413869737350262846050845534423559095094464736154023682741880250099108807481964296003442350031221905534789681565321279875080995012145) (17022630455895798787629597964827760990943759601808039527279440267715207392437217756328574296435665395626230414211343879130603046591075103683581303773771094556672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (17022630455895798787629597964827760990943759601808039527279440267715207392437217756328574296435665395626230414211343879130603046591075103683581303773771094556672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (921067314041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (17022630455895798787629597964827760990943759601808039527279440267715207392437217756328574296435665395626230414211343879130603046591075103683581303773771094556672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3014508074010904682666080428413869737350262846050845534423559095094464736154023682741880250099108807481964296003442350031221905534789681565321279875080995012145 : Int) * 921067314041 + (1 : Int) * 17022630455895798787629597964827760990943759601808039527279440267715207392437217756328574296435665395626230414211343879130603046591075103683581303773771094556672) * (17022630455895798787629597964827760990943759601808039527279440267715207392437217756328574296435665395626230414211343879130603046591075103683581303773771094556672 : Int) = (-3014508073992423264211209430102686710140951565599347505145650509656500548159009590118632911676267506415993376040993847927768742183376884227489410604305336303153 : Int) * 17022630455895798787629597964827760990943759601808039527279440267715207392437217756328574296435665395626230414211343879130603046591075103683581303773771094556672 * 921067314041 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F01LogY) * q11EdgeS004G019082F01LogP6) / ((1 : Rat) - (q11EdgeS004G019082F01LogY ^ 2))))) + ((q11EdgeS004G019082F01LogUp - q11EdgeS004G019082F01LogDown) / q11EdgeS004G019082F01LogDown)) = N3.frac (-3014508073992423264211209430102686710140951565599347505145650509656500548159009590118632911676267506415993376040993847927768742183376884227489410604305336303153) (17022630455895798787629597964827760990943759601808039527279440267715207392437217756328574296435665395626230414211343879130603046591075103683581303773771094556672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G019082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17022630455895798787629597964827760990943759601808039527279440267715207392437217756328574296435665395626230414211343879130603046591075103683581303773771094556672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8117022731731318849386977178968315597030525017646808398856849798066714950770005109943663738458473871052851874452278079572011493011033584443846370589147136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3014508073992423264211209430102686710140951565599347505145650509656500548159009590118632911676267506415993376040993847927768742183376884227489410604305336303153 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 17022630455895798787629597964827760990943759601808039527279440267715207392437217756328574296435665395626230414211343879130603046591075103683581303773771094556672) * (8117022731731318849386977178968315597030525017646808398856849798066714950770005109943663738458473871052851874452278079572011493011033584443846370589147136000000000000000000000 : Int) = (21067736220779273157453376409213933071597782753642048624890280974337723813245580628543317887844554721623187858801310434360941735732181579563107794589645047740261847685242154267 : Int) * 17022630455895798787629597964827760990943759601808039527279440267715207392437217756328574296435665395626230414211343879130603046591075103683581303773771094556672 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F01LogY) * q11EdgeS004G019082F01LogP6) / ((1 : Rat) - (q11EdgeS004G019082F01LogY ^ 2))))) + ((q11EdgeS004G019082F01LogUp - q11EdgeS004G019082F01LogDown) / q11EdgeS004G019082F01LogDown)) + ((q11EdgeS004G019082F01LogK : Rat) * L2.hi)) = N3.frac (21067736220779273157453376409213933071597782753642048624890280974337723813245580628543317887844554721623187858801310434360941735732181579563107794589645047740261847685242154267) (8117022731731318849386977178968315597030525017646808398856849798066714950770005109943663738458473871052851874452278079572011493011033584443846370589147136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (24351068195193956548160931536904946791091575052940425196570549394200144852310015329830991215375421613158555623356834238716034479033100753331539111767441408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2853782933870 : Int) * 24351068195193956548160931536904946791091575052940425196570549394200144852310015329830991215375421613158555623356834238716034479033100753331539111767441408000000000000000000000 ≤ (63203208662309430273117750431481466876471764387598701370835007355196848222458137140334309674853090772881597389209319065809786733670256527675823706709658902143634732983168415919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12970027286868877136706767728138943091768744316147636819178663375505132435856733554719384667899999209757111958757461742034672894547654623604290052113232059494621397051080966144 rfl
  have hInt115 : (63203208662309430273117750431481466876471764387598701370835007355196848222458137140334309674853090772881597389209319065809786733670256527675823706709658902143634732983168415919 : Int) * 1099511627776 < ((2853782933870 : Int)+1) * 24351068195193956548160931536904946791091575052940425196570549394200144852310015329830991215375421613158555623356834238716034479033100753331539111767441408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11381040908325079411454163808766003699322830736792788377391886018695012416453281775111606547475422403401443664599372496681361584485446129727249059654209348505378602948919033855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F01LogY) * q11EdgeS004G019082F01LogP6) / ((1 : Rat) - (q11EdgeS004G019082F01LogY ^ 2))))) + ((q11EdgeS004G019082F01LogK : Rat) * L2.lo))) = N3.frac (2853782933870) 1099511627776 := root129_rdn_cert (2853782933870 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8117022731731318849386977178968315597030525017646808398856849798066714950770005109943663738458473871052851874452278079572011493011033584443846370589147136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2853782933872 : Int)-1) * 8117022731731318849386977178968315597030525017646808398856849798066714950770005109943663738458473871052851874452278079572011493011033584443846370589147136000000000000000000000 < (21067736220779273157453376409213933071597782753642048624890280974337723813245580628543317887844554721623187858801310434360941735732181579563107794589645047740261847685242154267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6611071253973338905726714726777008205815555043350484224470297464881673327226039527084987395415665560864994745536099629227357344762184834722631869175491144869978730842074120191 rfl
  have hInt119 : (21067736220779273157453376409213933071597782753642048624890280974337723813245580628543317887844554721623187858801310434360941735732181579563107794589645047740261847685242154267 : Int) * 1099511627776 ≤ (2853782933872 : Int) * 8117022731731318849386977178968315597030525017646808398856849798066714950770005109943663738458473871052851874452278079572011493011033584443846370589147136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1505951477757979943660262452191307391214969974296324174386552333185041623543965582858676343042808310187857128916178450344654148248848749721214501413655991130021269157925879808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F01LogY) * q11EdgeS004G019082F01LogP6) / ((1 : Rat) - (q11EdgeS004G019082F01LogY ^ 2))))) + ((q11EdgeS004G019082F01LogUp - q11EdgeS004G019082F01LogDown) / q11EdgeS004G019082F01LogDown)) + ((q11EdgeS004G019082F01LogK : Rat) * L2.hi))) = N3.frac (2853782933872) 1099511627776 := root129_rup_cert (2853782933872 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G019082F01LogPositive.lo = N3.frac (1426891466935) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G019082F01LogPositive.hi = N3.frac (178361433367) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2853782933870 : Int) * 549755813888 = (1426891466935 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F01LogY) * q11EdgeS004G019082F01LogP6) / ((1 : Rat) - (q11EdgeS004G019082F01LogY ^ 2))))) + ((q11EdgeS004G019082F01LogK : Rat) * L2.lo))) = q11EdgeS004G019082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2853782933872 : Int) * 68719476736 = (178361433367 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G019082F01LogY * q11EdgeS004G019082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F01LogY) * q11EdgeS004G019082F01LogP6) / ((1 : Rat) - (q11EdgeS004G019082F01LogY ^ 2))))) + ((q11EdgeS004G019082F01LogUp - q11EdgeS004G019082F01LogDown) / q11EdgeS004G019082F01LogDown)) + ((q11EdgeS004G019082F01LogK : Rat) * L2.hi))) = q11EdgeS004G019082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G019082F01LogValue : QI := ⟨((1426891466935 : Rat) / 549755813888), ((178361433367 : Rat) / 68719476736)⟩
theorem q11EdgeS004G019082F01LogValue_exact : logI q11EdgeS004G019082F01LogArgument = q11EdgeS004G019082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G019082F01LogArgument q11EdgeS004G019082F01LogK q11EdgeS004G019082F01LogPositive q11EdgeS004G019082F01LogValue q11EdgeS004G019082F01LogK_exact q11EdgeS004G019082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F01LogArgument = N3.frac (704225722496604792642405269158925854091801) (52541244723610238664621815283570025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (52541244723610238664621815283570025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52541244723610238664621815283570024999999 rfl
  have hInt7 : (0 : Int) * 52541244723610238664621815283570025000000 < (704225722496604792642405269158925854091801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 704225722496604792642405269158925854091800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G019082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082F01LogPositive.lo = N3.frac (1426891466935) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G019082F01LogPositive.hi = N3.frac (178361433367) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G019082F01LogValue.lo = N3.frac (1426891466935) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G019082F01LogValue.hi = N3.frac (178361433367) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1426891466935 : Int) * 549755813888 = (1426891466935 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G019082F01LogPositive.lo = q11EdgeS004G019082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (178361433367 : Int) * 68719476736 = (178361433367 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G019082F01LogPositive.hi = q11EdgeS004G019082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G019082F01AtanMagnitude : Rat := ((820719496344578265349 : Rat) / 175057792790000000000)
def q11EdgeS004G019082F01AtanReduced : Rat := ((175057792790000000000 : Rat) / 820719496344578265349)
def q11EdgeS004G019082F01AtanRatio : Rat := ((-120488325184578265349 : Rat) / 3457935778168313061396)
def q11EdgeS004G019082F01AtanDown : Rat := ((-19155693317 : Rat) / 549755813888)
def q11EdgeS004G019082F01AtanUp : Rat := ((-38311386633 : Rat) / 1099511627776)
def q11EdgeS004G019082F01AtanIndex : Nat := 1
theorem q11EdgeS004G019082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G019082F01AtanArgument = q11EdgeS004G019082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G019082F01AtanArgument = N3.frac (820719496344578265349) (175057792790000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (0 : Int) * 175057792790000000000 ≤ (820719496344578265349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 820719496344578265349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G019082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G019082F01AtanMagnitude = N3.frac (820719496344578265349) (175057792790000000000) := rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (820719496344578265349 : Int) * 175057792790000000000 = (820719496344578265349 : Int) * 175057792790000000000 := rfl
  have hBridge11 : q11EdgeS004G019082F01AtanArgument = q11EdgeS004G019082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G019082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G019082F01AtanMagnitude = q11EdgeS004G019082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G019082F01AtanMagnitude = N3.frac (820719496344578265349) (175057792790000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (1 : Int) * 175057792790000000000 < (820719496344578265349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645661703554578265348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G019082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (820719496344578265349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (820719496344578265349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175057792790000000000 * (820719496344578265349 : Int) = (175057792790000000000 : Int) * 1 * (820719496344578265349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G019082F01AtanMagnitude) = N3.frac (175057792790000000000) (820719496344578265349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G019082F01AtanReduced = N3.frac (175057792790000000000) (820719496344578265349) := rfl
  have hInt14 : (820719496344578265349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (820719496344578265349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175057792790000000000 : Int) * 820719496344578265349 = (175057792790000000000 : Int) * 820719496344578265349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G019082F01AtanMagnitude) = q11EdgeS004G019082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G019082F01AtanIndex_exact : atIdx q11EdgeS004G019082F01AtanReduced = q11EdgeS004G019082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G019082F01AtanReduced = N3.frac (175057792790000000000) (820719496344578265349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (820719496344578265349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 820719496344578265348 rfl
  have hInt12 : (1 : Int) * 820719496344578265349 ≤ (175057792790000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579742845975421734651 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (820719496344578265349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 820719496344578265348 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (175057792790000000000 : Int) * 8 < (3 : Int) * 820719496344578265349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061696146713734796046 rfl
  have hBridge25 : q11EdgeS004G019082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G019082F01AtanIndex]
theorem q11EdgeS004G019082F01AtanRatio_exact : (q11EdgeS004G019082F01AtanReduced - (q11EdgeS004G019082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G019082F01AtanReduced * ((q11EdgeS004G019082F01AtanIndex : Rat) / 4)) = q11EdgeS004G019082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G019082F01AtanReduced = N3.frac (175057792790000000000) (820719496344578265349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G019082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G019082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G019082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G019082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (820719496344578265349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3282877985378313061396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175057792790000000000 : Int) * 4 - (1 : Int) * 820719496344578265349) * (3282877985378313061396 : Int) = (-120488325184578265349 : Int) * 820719496344578265349 * 4 := rfl
  have hBridge16 : (q11EdgeS004G019082F01AtanReduced - ((q11EdgeS004G019082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-120488325184578265349) (3282877985378313061396) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (820719496344578265349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (820719496344578265349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175057792790000000000 : Int) * (1 : Int) * (820719496344578265349 : Int) = (43764448197500000000 : Int) * 820719496344578265349 * 4 := rfl
  have hBridge22 : (q11EdgeS004G019082F01AtanReduced * ((q11EdgeS004G019082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (43764448197500000000) (820719496344578265349) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (820719496344578265349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (820719496344578265349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 820719496344578265349 + (43764448197500000000 : Int) * 1) * (820719496344578265349 : Int) = (864483944542078265349 : Int) * 1 * 820719496344578265349 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G019082F01AtanReduced * ((q11EdgeS004G019082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (864483944542078265349) (820719496344578265349) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3282877985378313061396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (820719496344578265349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3457935778168313061396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (864483944542078265349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-120488325184578265349 : Int) * 820719496344578265349 * (3457935778168313061396 : Int) = (-120488325184578265349 : Int) * 3282877985378313061396 * (864483944542078265349 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082F01AtanReduced - ((q11EdgeS004G019082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082F01AtanReduced * ((q11EdgeS004G019082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-120488325184578265349) (3457935778168313061396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G019082F01AtanRatio = N3.frac (-120488325184578265349) (3457935778168313061396) := rfl
  have hInt35 : (3457935778168313061396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3457935778168313061396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-120488325184578265349 : Int) * 3457935778168313061396 = (-120488325184578265349 : Int) * 3457935778168313061396 := rfl
  have hBridge38 : ((q11EdgeS004G019082F01AtanReduced - ((q11EdgeS004G019082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082F01AtanReduced * ((q11EdgeS004G019082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G019082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G019082F01AtanDown_exact : rdn q11EdgeS004G019082F01AtanRatio = q11EdgeS004G019082F01AtanDown := by
  have hBridge1 : q11EdgeS004G019082F01AtanRatio = N3.frac (-120488325184578265349) (3457935778168313061396) := rfl
  have hInt2 : 0 < (3457935778168313061396 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-38311386634 : Int) * 3457935778168313061396 ≤ (-120488325184578265349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1248233836744889047240 rfl
  have hInt4 : (-120488325184578265349 : Int) * 1099511627776 < ((-38311386634 : Int)+1) * 3457935778168313061396 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2209701941423424014155 rfl
  have hBridge5 : (rdn q11EdgeS004G019082F01AtanRatio) = N3.frac (-38311386634) 1099511627776 := root129_rdn_cert (-38311386634 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082F01AtanDown = N3.frac (-19155693317) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-38311386634 : Int) * 549755813888 = (-19155693317 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G019082F01AtanRatio) = q11EdgeS004G019082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G019082F01AtanUp_exact : rup q11EdgeS004G019082F01AtanRatio = q11EdgeS004G019082F01AtanUp := by
  have hBridge1 : q11EdgeS004G019082F01AtanRatio = N3.frac (-120488325184578265349) (3457935778168313061396) := rfl
  have hInt2 : 0 < (3457935778168313061396 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-38311386633 : Int)-1) * 3457935778168313061396 < (-120488325184578265349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1248233836744889047239 rfl
  have hInt4 : (-120488325184578265349 : Int) * 1099511627776 ≤ (-38311386633 : Int) * 3457935778168313061396 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2209701941423424014156 rfl
  have hBridge5 : (rup q11EdgeS004G019082F01AtanRatio) = N3.frac (-38311386633) 1099511627776 := root129_rup_cert (-38311386633 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082F01AtanUp = N3.frac (-38311386633) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-38311386633 : Int) * 1099511627776 = (-38311386633 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G019082F01AtanRatio) = q11EdgeS004G019082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G019082F01AtanH0 : Rat := ((8734255271431826173655168560850707053637729086648818507465619349981735521382152746085955234215209243836204642715672444317 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G019082F01AtanH1 : Rat := ((9629958666475518385690508391534913993788675849070560862738269987968673437837369414614242105037787 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G019082F01AtanH2 : Rat := ((19115065230420135175635926073955999697063375343633216022885135622636589037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G019082F01AtanH3 : Rat := ((9034510487622106827545470446477061870049864175055 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G019082F01AtanH4 : Rat := ((3321243538662135604279583 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G019082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082F01AtanP1 : Rat := ((366940586454958462489 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G019082F01AtanP2 : Rat := ((134645393987908845869732559698354820075121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G019082F01AtanP3 : Rat := ((49406859833382210247987997892170304256275378325065281640636169 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G019082F01AtanP4 : Rat := ((18129382122159199576577022358628895182343155935749531686028573851432624872083164641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G019082F01AtanP5 : Rat := ((6652406107971136094093237874656770864509153006440893031017473907466312152049547595879476509610809651449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G019082F01AtanP6 : Rat := ((2441037798595476404187304448923182387956301777657738652642868659293223272565530530126305260179178069999877999911679030996561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G019082F01AtanH6_exact : hsum (-q11EdgeS004G019082F01AtanDown ^ 2) 6 0 = q11EdgeS004G019082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G019082F01AtanDown = N3.frac (-19155693317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19155693317 : Int) * (-19155693317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366940586454958462489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F01AtanDown ^ 2) = (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) := pow_two q11EdgeS004G019082F01AtanDown
  have hBridge8 : (q11EdgeS004G019082F01AtanDown ^ 2) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F01AtanDown ^ 2)) = N3.frac (-366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G019082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G019082F01AtanH5_exact : hsum (-q11EdgeS004G019082F01AtanDown ^ 2) 5 1 = q11EdgeS004G019082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G019082F01AtanDown = N3.frac (-19155693317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19155693317 : Int) * (-19155693317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366940586454958462489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F01AtanDown ^ 2) = (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) := pow_two q11EdgeS004G019082F01AtanDown
  have hBridge8 : (q11EdgeS004G019082F01AtanDown ^ 2) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F01AtanDown ^ 2)) = N3.frac (-366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-366940586454958462489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F01AtanDown ^ 2)) * q11EdgeS004G019082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082F01AtanDown ^ 2)) * q11EdgeS004G019082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082F01AtanDown ^ 2)) * q11EdgeS004G019082F01AtanH6)) = q11EdgeS004G019082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F01AtanDown ^ 2) 5 0 q11EdgeS004G019082F01AtanH6 q11EdgeS004G019082F01AtanH5 q11EdgeS004G019082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4c4132fcf4dbfd5d : q11EdgeS004G019082F01AtanH4 = N3.frac (3321243538662135604279583) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G019082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F01AtanH4_exact : hsum (-q11EdgeS004G019082F01AtanDown ^ 2) 4 2 = q11EdgeS004G019082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G019082F01AtanDown = N3.frac (-19155693317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19155693317 : Int) * (-19155693317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366940586454958462489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F01AtanDown ^ 2) = (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) := pow_two q11EdgeS004G019082F01AtanDown
  have hBridge8 : (q11EdgeS004G019082F01AtanDown ^ 2) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F01AtanDown ^ 2)) = N3.frac (-366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F01AtanH4 = N3.frac (3321243538662135604279583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4c4132fcf4dbfd5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-366940586454958462489 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-366940586454958462489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F01AtanDown ^ 2)) * q11EdgeS004G019082F01AtanH5) = N3.frac (-366940586454958462489) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-366940586454958462489 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321243538662135604279583 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082F01AtanDown ^ 2)) * q11EdgeS004G019082F01AtanH5)) = N3.frac (3321243538662135604279583) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321243538662135604279583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321243538662135604279583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082F01AtanDown ^ 2)) * q11EdgeS004G019082F01AtanH5)) = q11EdgeS004G019082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F01AtanDown ^ 2) 4 1 q11EdgeS004G019082F01AtanH5 q11EdgeS004G019082F01AtanH4 q11EdgeS004G019082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4a1d062e81841538 : q11EdgeS004G019082F01AtanH3 = N3.frac (9034510487622106827545470446477061870049864175055) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G019082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F01AtanH3_exact : hsum (-q11EdgeS004G019082F01AtanDown ^ 2) 3 3 = q11EdgeS004G019082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G019082F01AtanDown = N3.frac (-19155693317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19155693317 : Int) * (-19155693317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366940586454958462489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F01AtanDown ^ 2) = (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) := pow_two q11EdgeS004G019082F01AtanDown
  have hBridge8 : (q11EdgeS004G019082F01AtanDown ^ 2) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F01AtanDown ^ 2)) = N3.frac (-366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F01AtanH3 = N3.frac (9034510487622106827545470446477061870049864175055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4a1d062e81841538
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F01AtanH4 = N3.frac (3321243538662135604279583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4c4132fcf4dbfd5d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-366940586454958462489 : Int) * (3321243538662135604279583 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1218699051836425548547065136419902010174062087 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F01AtanDown ^ 2)) * q11EdgeS004G019082F01AtanH4) = N3.frac (-1218699051836425548547065136419902010174062087) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1218699051836425548547065136419902010174062087 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9034510487622106827545470446477061870049864175055 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082F01AtanDown ^ 2)) * q11EdgeS004G019082F01AtanH4)) = N3.frac (9034510487622106827545470446477061870049864175055) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9034510487622106827545470446477061870049864175055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9034510487622106827545470446477061870049864175055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082F01AtanDown ^ 2)) * q11EdgeS004G019082F01AtanH4)) = q11EdgeS004G019082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F01AtanDown ^ 2) 3 2 q11EdgeS004G019082F01AtanH4 q11EdgeS004G019082F01AtanH3 q11EdgeS004G019082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e3e3168fa2dee0ee : q11EdgeS004G019082F01AtanH2 = N3.frac (19115065230420135175635926073955999697063375343633216022885135622636589037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G019082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F01AtanH2_exact : hsum (-q11EdgeS004G019082F01AtanDown ^ 2) 2 4 = q11EdgeS004G019082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G019082F01AtanDown = N3.frac (-19155693317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19155693317 : Int) * (-19155693317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366940586454958462489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F01AtanDown ^ 2) = (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) := pow_two q11EdgeS004G019082F01AtanDown
  have hBridge8 : (q11EdgeS004G019082F01AtanDown ^ 2) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F01AtanDown ^ 2)) = N3.frac (-366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F01AtanH2 = N3.frac (19115065230420135175635926073955999697063375343633216022885135622636589037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e3e3168fa2dee0ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F01AtanH3 = N3.frac (9034510487622106827545470446477061870049864175055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4a1d062e81841538
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-366940586454958462489 : Int) * (9034510487622106827545470446477061870049864175055 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3315128576661528626643435255182971426219745444619101605076305147011895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F01AtanDown ^ 2)) * q11EdgeS004G019082F01AtanH3) = N3.frac (-3315128576661528626643435255182971426219745444619101605076305147011895) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3315128576661528626643435255182971426219745444619101605076305147011895 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19115065230420135175635926073955999697063375343633216022885135622636589037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082F01AtanDown ^ 2)) * q11EdgeS004G019082F01AtanH3)) = N3.frac (19115065230420135175635926073955999697063375343633216022885135622636589037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19115065230420135175635926073955999697063375343633216022885135622636589037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19115065230420135175635926073955999697063375343633216022885135622636589037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082F01AtanDown ^ 2)) * q11EdgeS004G019082F01AtanH3)) = q11EdgeS004G019082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F01AtanDown ^ 2) 2 3 q11EdgeS004G019082F01AtanH3 q11EdgeS004G019082F01AtanH2 q11EdgeS004G019082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0b9b53a04950851b : q11EdgeS004G019082F01AtanH1 = N3.frac (9629958666475518385690508391534913993788675849070560862738269987968673437837369414614242105037787) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G019082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F01AtanH1_exact : hsum (-q11EdgeS004G019082F01AtanDown ^ 2) 1 5 = q11EdgeS004G019082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G019082F01AtanDown = N3.frac (-19155693317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19155693317 : Int) * (-19155693317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366940586454958462489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F01AtanDown ^ 2) = (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) := pow_two q11EdgeS004G019082F01AtanDown
  have hBridge8 : (q11EdgeS004G019082F01AtanDown ^ 2) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F01AtanDown ^ 2)) = N3.frac (-366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F01AtanH1 = N3.frac (9629958666475518385690508391534913993788675849070560862738269987968673437837369414614242105037787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0b9b53a04950851b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F01AtanH2 = N3.frac (19115065230420135175635926073955999697063375343633216022885135622636589037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e3e3168fa2dee0ee
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-366940586454958462489 : Int) * (19115065230420135175635926073955999697063375343633216022885135622636589037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-7014093245775150115155946847244960766494945155743626671234141072981965587004941934668873133093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F01AtanDown ^ 2)) * q11EdgeS004G019082F01AtanH2) = N3.frac (-7014093245775150115155946847244960766494945155743626671234141072981965587004941934668873133093) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-7014093245775150115155946847244960766494945155743626671234141072981965587004941934668873133093 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9629958666475518385690508391534913993788675849070560862738269987968673437837369414614242105037787 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082F01AtanDown ^ 2)) * q11EdgeS004G019082F01AtanH2)) = N3.frac (9629958666475518385690508391534913993788675849070560862738269987968673437837369414614242105037787) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9629958666475518385690508391534913993788675849070560862738269987968673437837369414614242105037787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9629958666475518385690508391534913993788675849070560862738269987968673437837369414614242105037787 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082F01AtanDown ^ 2)) * q11EdgeS004G019082F01AtanH2)) = q11EdgeS004G019082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F01AtanDown ^ 2) 1 4 q11EdgeS004G019082F01AtanH2 q11EdgeS004G019082F01AtanH1 q11EdgeS004G019082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ff0af18dbb045aa6 : q11EdgeS004G019082F01AtanH0 = N3.frac (8734255271431826173655168560850707053637729086648818507465619349981735521382152746085955234215209243836204642715672444317) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G019082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F01AtanH0_exact : hsum (-q11EdgeS004G019082F01AtanDown ^ 2) 0 6 = q11EdgeS004G019082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G019082F01AtanDown = N3.frac (-19155693317) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19155693317 : Int) * (-19155693317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366940586454958462489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F01AtanDown ^ 2) = (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) := pow_two q11EdgeS004G019082F01AtanDown
  have hBridge8 : (q11EdgeS004G019082F01AtanDown ^ 2) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F01AtanDown ^ 2)) = N3.frac (-366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F01AtanH0 = N3.frac (8734255271431826173655168560850707053637729086648818507465619349981735521382152746085955234215209243836204642715672444317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ff0af18dbb045aa6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F01AtanH1 = N3.frac (9629958666475518385690508391534913993788675849070560862738269987968673437837369414614242105037787) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0b9b53a04950851b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-366940586454958462489 : Int) * (9629958666475518385690508391534913993788675849070560862738269987968673437837369414614242105037787 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-3533622680613536459831371757140743776753893969598945618594195343795738665068679101272450468069648669073180414767071843 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F01AtanDown ^ 2)) * q11EdgeS004G019082F01AtanH1) = N3.frac (-3533622680613536459831371757140743776753893969598945618594195343795738665068679101272450468069648669073180414767071843) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-3533622680613536459831371757140743776753893969598945618594195343795738665068679101272450468069648669073180414767071843 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734255271431826173655168560850707053637729086648818507465619349981735521382152746085955234215209243836204642715672444317 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082F01AtanDown ^ 2)) * q11EdgeS004G019082F01AtanH1)) = N3.frac (8734255271431826173655168560850707053637729086648818507465619349981735521382152746085955234215209243836204642715672444317) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8734255271431826173655168560850707053637729086648818507465619349981735521382152746085955234215209243836204642715672444317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734255271431826173655168560850707053637729086648818507465619349981735521382152746085955234215209243836204642715672444317 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082F01AtanDown ^ 2)) * q11EdgeS004G019082F01AtanH1)) = q11EdgeS004G019082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F01AtanDown ^ 2) 0 5 q11EdgeS004G019082F01AtanH1 q11EdgeS004G019082F01AtanH0 q11EdgeS004G019082F01AtanH1_exact hBridge33
theorem q11EdgeS004G019082F01AtanP0_exact : (q11EdgeS004G019082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G019082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G019082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_466aadb8a6d971b4 : q11EdgeS004G019082F01AtanP1 = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G019082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F01AtanP1_exact : (q11EdgeS004G019082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G019082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G019082F01AtanP1 = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_466aadb8a6d971b4
  have hBridge2 : q11EdgeS004G019082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082F01AtanDown = N3.frac (-19155693317) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19155693317 : Int) * (-19155693317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366940586454958462489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F01AtanDown ^ 2) = (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) := pow_two q11EdgeS004G019082F01AtanDown
  have hBridge10 : (q11EdgeS004G019082F01AtanDown ^ 2) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (366940586454958462489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366940586454958462489 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F01AtanP0 * (q11EdgeS004G019082F01AtanDown ^ 2)) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (366940586454958462489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (366940586454958462489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F01AtanP0 * (q11EdgeS004G019082F01AtanDown ^ 2)) = q11EdgeS004G019082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F01AtanDown ^ 2) 0 q11EdgeS004G019082F01AtanP0 q11EdgeS004G019082F01AtanP1 q11EdgeS004G019082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_30194196d29b08e7 : q11EdgeS004G019082F01AtanP2 = N3.frac (134645393987908845869732559698354820075121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G019082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F01AtanP2_exact : (q11EdgeS004G019082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G019082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G019082F01AtanP2 = N3.frac (134645393987908845869732559698354820075121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_30194196d29b08e7
  have hBridge2 : q11EdgeS004G019082F01AtanP1 = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_466aadb8a6d971b4
  have hBridge3 : q11EdgeS004G019082F01AtanDown = N3.frac (-19155693317) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19155693317 : Int) * (-19155693317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366940586454958462489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F01AtanDown ^ 2) = (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) := pow_two q11EdgeS004G019082F01AtanDown
  have hBridge10 : (q11EdgeS004G019082F01AtanDown ^ 2) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (366940586454958462489 : Int) * (366940586454958462489 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (134645393987908845869732559698354820075121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F01AtanP1 * (q11EdgeS004G019082F01AtanDown ^ 2)) = N3.frac (134645393987908845869732559698354820075121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134645393987908845869732559698354820075121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (134645393987908845869732559698354820075121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F01AtanP1 * (q11EdgeS004G019082F01AtanDown ^ 2)) = q11EdgeS004G019082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F01AtanDown ^ 2) 1 q11EdgeS004G019082F01AtanP1 q11EdgeS004G019082F01AtanP2 q11EdgeS004G019082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c9047b1bf09e41c6 : q11EdgeS004G019082F01AtanP3 = N3.frac (49406859833382210247987997892170304256275378325065281640636169) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G019082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F01AtanP3_exact : (q11EdgeS004G019082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G019082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G019082F01AtanP3 = N3.frac (49406859833382210247987997892170304256275378325065281640636169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c9047b1bf09e41c6
  have hBridge2 : q11EdgeS004G019082F01AtanP2 = N3.frac (134645393987908845869732559698354820075121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_30194196d29b08e7
  have hBridge3 : q11EdgeS004G019082F01AtanDown = N3.frac (-19155693317) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19155693317 : Int) * (-19155693317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366940586454958462489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F01AtanDown ^ 2) = (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) := pow_two q11EdgeS004G019082F01AtanDown
  have hBridge10 : (q11EdgeS004G019082F01AtanDown ^ 2) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (134645393987908845869732559698354820075121 : Int) * (366940586454958462489 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (49406859833382210247987997892170304256275378325065281640636169 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F01AtanP2 * (q11EdgeS004G019082F01AtanDown ^ 2)) = N3.frac (49406859833382210247987997892170304256275378325065281640636169) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49406859833382210247987997892170304256275378325065281640636169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (49406859833382210247987997892170304256275378325065281640636169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F01AtanP2 * (q11EdgeS004G019082F01AtanDown ^ 2)) = q11EdgeS004G019082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F01AtanDown ^ 2) 2 q11EdgeS004G019082F01AtanP2 q11EdgeS004G019082F01AtanP3 q11EdgeS004G019082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d0251cc42dd46ea9 : q11EdgeS004G019082F01AtanP4 = N3.frac (18129382122159199576577022358628895182343155935749531686028573851432624872083164641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G019082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F01AtanP4_exact : (q11EdgeS004G019082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G019082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G019082F01AtanP4 = N3.frac (18129382122159199576577022358628895182343155935749531686028573851432624872083164641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d0251cc42dd46ea9
  have hBridge2 : q11EdgeS004G019082F01AtanP3 = N3.frac (49406859833382210247987997892170304256275378325065281640636169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c9047b1bf09e41c6
  have hBridge3 : q11EdgeS004G019082F01AtanDown = N3.frac (-19155693317) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19155693317 : Int) * (-19155693317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366940586454958462489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F01AtanDown ^ 2) = (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) := pow_two q11EdgeS004G019082F01AtanDown
  have hBridge10 : (q11EdgeS004G019082F01AtanDown ^ 2) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49406859833382210247987997892170304256275378325065281640636169 : Int) * (366940586454958462489 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (18129382122159199576577022358628895182343155935749531686028573851432624872083164641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F01AtanP3 * (q11EdgeS004G019082F01AtanDown ^ 2)) = N3.frac (18129382122159199576577022358628895182343155935749531686028573851432624872083164641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18129382122159199576577022358628895182343155935749531686028573851432624872083164641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (18129382122159199576577022358628895182343155935749531686028573851432624872083164641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F01AtanP3 * (q11EdgeS004G019082F01AtanDown ^ 2)) = q11EdgeS004G019082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F01AtanDown ^ 2) 3 q11EdgeS004G019082F01AtanP3 q11EdgeS004G019082F01AtanP4 q11EdgeS004G019082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1e9d8c40377f76b0 : q11EdgeS004G019082F01AtanP5 = N3.frac (6652406107971136094093237874656770864509153006440893031017473907466312152049547595879476509610809651449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G019082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F01AtanP5_exact : (q11EdgeS004G019082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G019082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G019082F01AtanP5 = N3.frac (6652406107971136094093237874656770864509153006440893031017473907466312152049547595879476509610809651449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1e9d8c40377f76b0
  have hBridge2 : q11EdgeS004G019082F01AtanP4 = N3.frac (18129382122159199576577022358628895182343155935749531686028573851432624872083164641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d0251cc42dd46ea9
  have hBridge3 : q11EdgeS004G019082F01AtanDown = N3.frac (-19155693317) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19155693317 : Int) * (-19155693317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366940586454958462489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F01AtanDown ^ 2) = (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) := pow_two q11EdgeS004G019082F01AtanDown
  have hBridge10 : (q11EdgeS004G019082F01AtanDown ^ 2) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18129382122159199576577022358628895182343155935749531686028573851432624872083164641 : Int) * (366940586454958462489 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6652406107971136094093237874656770864509153006440893031017473907466312152049547595879476509610809651449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F01AtanP4 * (q11EdgeS004G019082F01AtanDown ^ 2)) = N3.frac (6652406107971136094093237874656770864509153006440893031017473907466312152049547595879476509610809651449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6652406107971136094093237874656770864509153006440893031017473907466312152049547595879476509610809651449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6652406107971136094093237874656770864509153006440893031017473907466312152049547595879476509610809651449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F01AtanP4 * (q11EdgeS004G019082F01AtanDown ^ 2)) = q11EdgeS004G019082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F01AtanDown ^ 2) 4 q11EdgeS004G019082F01AtanP4 q11EdgeS004G019082F01AtanP5 q11EdgeS004G019082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_44106a57af3e9fe4 : q11EdgeS004G019082F01AtanP6 = N3.frac (2441037798595476404187304448923182387956301777657738652642868659293223272565530530126305260179178069999877999911679030996561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G019082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F01AtanP6_exact : (q11EdgeS004G019082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G019082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G019082F01AtanP6 = N3.frac (2441037798595476404187304448923182387956301777657738652642868659293223272565530530126305260179178069999877999911679030996561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_44106a57af3e9fe4
  have hBridge2 : q11EdgeS004G019082F01AtanP5 = N3.frac (6652406107971136094093237874656770864509153006440893031017473907466312152049547595879476509610809651449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1e9d8c40377f76b0
  have hBridge3 : q11EdgeS004G019082F01AtanDown = N3.frac (-19155693317) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19155693317 : Int) * (-19155693317 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (366940586454958462489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F01AtanDown ^ 2) = (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanDown) := pow_two q11EdgeS004G019082F01AtanDown
  have hBridge10 : (q11EdgeS004G019082F01AtanDown ^ 2) = N3.frac (366940586454958462489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6652406107971136094093237874656770864509153006440893031017473907466312152049547595879476509610809651449 : Int) * (366940586454958462489 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2441037798595476404187304448923182387956301777657738652642868659293223272565530530126305260179178069999877999911679030996561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F01AtanP5 * (q11EdgeS004G019082F01AtanDown ^ 2)) = N3.frac (2441037798595476404187304448923182387956301777657738652642868659293223272565530530126305260179178069999877999911679030996561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2441037798595476404187304448923182387956301777657738652642868659293223272565530530126305260179178069999877999911679030996561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2441037798595476404187304448923182387956301777657738652642868659293223272565530530126305260179178069999877999911679030996561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F01AtanP5 * (q11EdgeS004G019082F01AtanDown ^ 2)) = q11EdgeS004G019082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F01AtanDown ^ 2) 5 q11EdgeS004G019082F01AtanP5 q11EdgeS004G019082F01AtanP6 q11EdgeS004G019082F01AtanP5_exact hBridge19
def q11EdgeS004G019082F01AtanSeries : QI := ⟨((-657365291904664982152826626184122752222867032827825797037344777852399020516422571267669644768505458780722110709299840350373736352901737797214194610657908413 : Rat) / (45045 * 2 ^ 507)), ((-657365291887499556603075371243582390780786073159561429556474114316723734662930420811076491616008698316397933092784203044992332021373941649992188709859666243 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G019082F01AtanShifted : QI := ⟨((378252052259763239486185247534829859170927168095018017636767669377053782478921320344012834240406609365554207913085056058934444813984014516525815832952368093426150056814547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((378252052261400262037483238734638635963355705170158566691546714064559676981057027677922925826368255749550380279377403739183658714290567180068202353242957473471308346005549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G019082F01AtanPositive : QI := ⟨((2449063985148328367109607658221586761611037948874266061956864214484343784223130185775276042398715649461225599456688647824565024813508760872556769812115312075293940644734931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2449063985149965389669905275882130506087471864971232734291159777785375670756654739524950925663086021756154199881380675238631480577006594261111985392532208067282896756512813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G019082F01AtanValue : QI := ⟨((1496047830755 : Rat) / 1099511627776), ((1496047830757 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_41e4a272b0f8b59f : q11EdgeS004G019082F01AtanSeries.lo = N3.frac (-657365291904664982152826626184122752222867032827825797037344777852399020516422571267669644768505458780722110709299840350373736352901737797214194610657908413) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf86eb048a4dfb76 : q11EdgeS004G019082F01AtanSeries.hi = N3.frac (-657365291887499556603075371243582390780786073159561429556474114316723734662930420811076491616008698316397933092784203044992332021373941649992188709859666243) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F01AtanSeries_exact : atser q11EdgeS004G019082F01AtanRatio = q11EdgeS004G019082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G019082F01AtanRatio q11EdgeS004G019082F01AtanDown q11EdgeS004G019082F01AtanUp q11EdgeS004G019082F01AtanH0 q11EdgeS004G019082F01AtanP6 q11EdgeS004G019082F01AtanSeries
    q11EdgeS004G019082F01AtanDown_exact q11EdgeS004G019082F01AtanUp_exact q11EdgeS004G019082F01AtanH0_exact q11EdgeS004G019082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F01AtanDown = N3.frac (-19155693317) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G019082F01AtanUp = N3.frac (-38311386633) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G019082F01AtanH0 = N3.frac (8734255271431826173655168560850707053637729086648818507465619349981735521382152746085955234215209243836204642715672444317) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ff0af18dbb045aa6
  have hBridge7 : q11EdgeS004G019082F01AtanP6 = N3.frac (2441037798595476404187304448923182387956301777657738652642868659293223272565530530126305260179178069999877999911679030996561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_44106a57af3e9fe4
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-19155693317 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19155693316 rfl
  have hBridge11 : q11EdgeS004G019082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-19155693317 : Int) * (8734255271431826173655168560850707053637729086648818507465619349981735521382152746085955234215209243836204642715672444317 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-167310715331938653655791993863596396942093007604175286609405079189711015199001613961271930587617453451909808717112979372764211529489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanH0) = N3.frac (-167310715331938653655791993863596396942093007604175286609405079189711015199001613961271930587617453451909808717112979372764211529489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G019082F01AtanDown) = N3.frac (19155693317) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-19155693317) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (19155693317 : Int) * (2441037798595476404187304448923182387956301777657738652642868659293223272565530530126305260179178069999877999911679030996561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (46759771445099759342121938648482172715346631250313564221763583564531946985672402620499932838316227578049621193723476604309859397682837 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G019082F01AtanDown) * q11EdgeS004G019082F01AtanP6) = N3.frac (46759771445099759342121938648482172715346631250313564221763583564531946985672402620499932838316227578049621193723476604309859397682837) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (46759771445099759342121938648482172715346631250313564221763583564531946985672402620499932838316227578049621193723476604309859397682837 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (46759771445099759342121938648482172715346631250313564221763583564531946985672402620499932838316227578049621193723476604309859397682837 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G019082F01AtanDown) * q11EdgeS004G019082F01AtanP6) / (13 : Rat)) = N3.frac (46759771445099759342121938648482172715346631250313564221763583564531946985672402620499932838316227578049621193723476604309859397682837) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-167310715331938653655791993863596396942093007604175286609405079189711015199001613961271930587617453451909808717112979372764211529489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (46759771445099759342121938648482172715346631250313564221763583564531946985672402620499932838316227578049621193723476604309859397682837 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-657365291904664982152826626184122752222867032827825797037344777852399020516422571267669644768505458780722110709299840350373736352901737797214194610657908413 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanH0) - (((-q11EdgeS004G019082F01AtanDown) * q11EdgeS004G019082F01AtanP6) / (13 : Rat))) = N3.frac (-657365291904664982152826626184122752222867032827825797037344777852399020516422571267669644768505458780722110709299840350373736352901737797214194610657908413) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-167310715331938653655791993863596396942093007604175286609405079189711015199001613961271930587617453451909808717112979372764211529489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (46759771445099759342121938648482172715346631250313564221763583564531946985672402620499932838316227578049621193723476604309859397682837 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-657365291904664981828781410069581419981961997993844340119992623287726020459600937165463252157795708620657576139768383234489861480398044929346868984715848003 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanH0) + (((-q11EdgeS004G019082F01AtanDown) * q11EdgeS004G019082F01AtanP6) / (13 : Rat))) = N3.frac (-657365291904664981828781410069581419981961997993844340119992623287726020459600937165463252157795708620657576139768383234489861480398044929346868984715848003) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-38311386633 : Int) * 549755813888 - (-19155693317 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G019082F01AtanUp - q11EdgeS004G019082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-657365291904664981828781410069581419981961997993844340119992623287726020459600937165463252157795708620657576139768383234489861480398044929346868984715848003 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-657365291887499556603075371243582390780786073159561429556474114316723734662930420811076491616008698316397933092784203044992332021373941649992188709859666243 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanH0) + (((-q11EdgeS004G019082F01AtanDown) * q11EdgeS004G019082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G019082F01AtanUp - q11EdgeS004G019082F01AtanDown)) = N3.frac (-657365291887499556603075371243582390780786073159561429556474114316723734662930420811076491616008698316397933092784203044992332021373941649992188709859666243) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G019082F01AtanSeries.lo = N3.frac (-657365291904664982152826626184122752222867032827825797037344777852399020516422571267669644768505458780722110709299840350373736352901737797214194610657908413) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_41e4a272b0f8b59f
  have hBridge53 : q11EdgeS004G019082F01AtanSeries.hi = N3.frac (-657365291887499556603075371243582390780786073159561429556474114316723734662930420811076491616008698316397933092784203044992332021373941649992188709859666243) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf86eb048a4dfb76
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-657365291904664982152826626184122752222867032827825797037344777852399020516422571267669644768505458780722110709299840350373736352901737797214194610657908413 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-657365291904664982152826626184122752222867032827825797037344777852399020516422571267669644768505458780722110709299840350373736352901737797214194610657908413 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanH0) - (((-q11EdgeS004G019082F01AtanDown) * q11EdgeS004G019082F01AtanP6) / (13 : Rat))) = q11EdgeS004G019082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-657365291887499556603075371243582390780786073159561429556474114316723734662930420811076491616008698316397933092784203044992332021373941649992188709859666243 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-657365291887499556603075371243582390780786073159561429556474114316723734662930420811076491616008698316397933092784203044992332021373941649992188709859666243 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G019082F01AtanDown * q11EdgeS004G019082F01AtanH0) + (((-q11EdgeS004G019082F01AtanDown) * q11EdgeS004G019082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G019082F01AtanUp - q11EdgeS004G019082F01AtanDown)) = q11EdgeS004G019082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f7297e51ec7f77ec : q11EdgeS004G019082F01AtanShifted.lo = N3.frac (378252052259763239486185247534829859170927168095018017636767669377053782478921320344012834240406609365554207913085056058934444813984014516525815832952368093426150056814547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55fdb110fe6decea : q11EdgeS004G019082F01AtanShifted.hi = N3.frac (378252052261400262037483238734638635963355705170158566691546714064559676981057027677922925826368255749550380279377403739183658714290567180068202353242957473471308346005549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F01AtanShifted_exact : atanS q11EdgeS004G019082F01AtanReduced = q11EdgeS004G019082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G019082F01AtanReduced q11EdgeS004G019082F01AtanRatio q11EdgeS004G019082F01AtanIndex q11EdgeS004G019082F01AtanSeries q11EdgeS004G019082F01AtanShifted
    q11EdgeS004G019082F01AtanIndex_exact q11EdgeS004G019082F01AtanRatio_exact q11EdgeS004G019082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G019082F01AtanSeries.lo = N3.frac (-657365291904664982152826626184122752222867032827825797037344777852399020516422571267669644768505458780722110709299840350373736352901737797214194610657908413) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_41e4a272b0f8b59f
  have hBridge9 : q11EdgeS004G019082F01AtanSeries.hi = N3.frac (-657365291887499556603075371243582390780786073159561429556474114316723734662930420811076491616008698316397933092784203044992332021373941649992188709859666243) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf86eb048a4dfb76
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-657365291904664982152826626184122752222867032827825797037344777852399020516422571267669644768505458780722110709299840350373736352901737797214194610657908413 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (378252052259763239486185247534829859170927168095018017636767669377053782478921320344012834240406609365554207913085056058934444813984014516525815832952368093426150056814547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G019082F01AtanSeries.lo) = N3.frac (378252052259763239486185247534829859170927168095018017636767669377053782478921320344012834240406609365554207913085056058934444813984014516525815832952368093426150056814547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-657365291887499556603075371243582390780786073159561429556474114316723734662930420811076491616008698316397933092784203044992332021373941649992188709859666243 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (378252052261400262037483238734638635963355705170158566691546714064559676981057027677922925826368255749550380279377403739183658714290567180068202353242957473471308346005549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G019082F01AtanSeries.hi) = N3.frac (378252052261400262037483238734638635963355705170158566691546714064559676981057027677922925826368255749550380279377403739183658714290567180068202353242957473471308346005549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G019082F01AtanShifted.lo = N3.frac (378252052259763239486185247534829859170927168095018017636767669377053782478921320344012834240406609365554207913085056058934444813984014516525815832952368093426150056814547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f7297e51ec7f77ec
  have hBridge21 : q11EdgeS004G019082F01AtanShifted.hi = N3.frac (378252052261400262037483238734638635963355705170158566691546714064559676981057027677922925826368255749550380279377403739183658714290567180068202353242957473471308346005549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55fdb110fe6decea
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (378252052259763239486185247534829859170927168095018017636767669377053782478921320344012834240406609365554207913085056058934444813984014516525815832952368093426150056814547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (378252052259763239486185247534829859170927168095018017636767669377053782478921320344012834240406609365554207913085056058934444813984014516525815832952368093426150056814547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G019082F01AtanSeries.lo) = q11EdgeS004G019082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (378252052261400262037483238734638635963355705170158566691546714064559676981057027677922925826368255749550380279377403739183658714290567180068202353242957473471308346005549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (378252052261400262037483238734638635963355705170158566691546714064559676981057027677922925826368255749550380279377403739183658714290567180068202353242957473471308346005549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G019082F01AtanSeries.hi) = q11EdgeS004G019082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G019082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cd89dde4ed335952 : q11EdgeS004G019082F01AtanPositive.lo = N3.frac (2449063985148328367109607658221586761611037948874266061956864214484343784223130185775276042398715649461225599456688647824565024813508760872556769812115312075293940644734931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c06d5583d2832813 : q11EdgeS004G019082F01AtanPositive.hi = N3.frac (2449063985149965389669905275882130506087471864971232734291159777785375670756654739524950925663086021756154199881380675238631480577006594261111985392532208067282896756512813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F01AtanPositive_exact : atanP q11EdgeS004G019082F01AtanMagnitude = q11EdgeS004G019082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G019082F01AtanMagnitude q11EdgeS004G019082F01AtanReduced q11EdgeS004G019082F01AtanShifted q11EdgeS004G019082F01AtanPositive
    q11EdgeS004G019082F01AtanReduced_exact q11EdgeS004G019082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F01AtanMagnitude = N3.frac (820719496344578265349) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (1 : Int) * 175057792790000000000 < (820719496344578265349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645661703554578265348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G019082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G019082F01AtanShifted.lo = N3.frac (378252052259763239486185247534829859170927168095018017636767669377053782478921320344012834240406609365554207913085056058934444813984014516525815832952368093426150056814547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f7297e51ec7f77ec
  have hBridge24 : q11EdgeS004G019082F01AtanShifted.hi = N3.frac (378252052261400262037483238734638635963355705170158566691546714064559676981057027677922925826368255749550380279377403739183658714290567180068202353242957473471308346005549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55fdb110fe6decea
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (378252052261400262037483238734638635963355705170158566691546714064559676981057027677922925826368255749550380279377403739183658714290567180068202353242957473471308346005549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2449063985148328367109607658221586761611037948874266061956864214484343784223130185775276042398715649461225599456688647824565024813508760872556769812115312075293940644734931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082F01AtanShifted.hi) = N3.frac (2449063985148328367109607658221586761611037948874266061956864214484343784223130185775276042398715649461225599456688647824565024813508760872556769812115312075293940644734931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (378252052259763239486185247534829859170927168095018017636767669377053782478921320344012834240406609365554207913085056058934444813984014516525815832952368093426150056814547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2449063985149965389669905275882130506087471864971232734291159777785375670756654739524950925663086021756154199881380675238631480577006594261111985392532208067282896756512813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082F01AtanShifted.lo) = N3.frac (2449063985149965389669905275882130506087471864971232734291159777785375670756654739524950925663086021756154199881380675238631480577006594261111985392532208067282896756512813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G019082F01AtanPositive.lo = N3.frac (2449063985148328367109607658221586761611037948874266061956864214484343784223130185775276042398715649461225599456688647824565024813508760872556769812115312075293940644734931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd89dde4ed335952
  have hBridge46 : q11EdgeS004G019082F01AtanPositive.hi = N3.frac (2449063985149965389669905275882130506087471864971232734291159777785375670756654739524950925663086021756154199881380675238631480577006594261111985392532208067282896756512813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c06d5583d2832813
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2449063985148328367109607658221586761611037948874266061956864214484343784223130185775276042398715649461225599456688647824565024813508760872556769812115312075293940644734931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2449063985148328367109607658221586761611037948874266061956864214484343784223130185775276042398715649461225599456688647824565024813508760872556769812115312075293940644734931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082F01AtanShifted.hi) = q11EdgeS004G019082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2449063985149965389669905275882130506087471864971232734291159777785375670756654739524950925663086021756154199881380675238631480577006594261111985392532208067282896756512813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2449063985149965389669905275882130506087471864971232734291159777785375670756654739524950925663086021756154199881380675238631480577006594261111985392532208067282896756512813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082F01AtanShifted.lo) = q11EdgeS004G019082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G019082F01AtanValue_exact : atanI q11EdgeS004G019082F01AtanArgument = q11EdgeS004G019082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G019082F01AtanArgument q11EdgeS004G019082F01AtanMagnitude q11EdgeS004G019082F01AtanPositive q11EdgeS004G019082F01AtanValue
    q11EdgeS004G019082F01AtanMagnitude_exact q11EdgeS004G019082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F01AtanArgument = N3.frac (820719496344578265349) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (0 : Int) * 175057792790000000000 ≤ (820719496344578265349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 820719496344578265349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G019082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082F01AtanPositive.lo = N3.frac (2449063985148328367109607658221586761611037948874266061956864214484343784223130185775276042398715649461225599456688647824565024813508760872556769812115312075293940644734931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd89dde4ed335952
  have hBridge10 : q11EdgeS004G019082F01AtanPositive.hi = N3.frac (2449063985149965389669905275882130506087471864971232734291159777785375670756654739524950925663086021756154199881380675238631480577006594261111985392532208067282896756512813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c06d5583d2832813
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1496047830755 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2449063985148328367109607658221586761611037948874266061956864214484343784223130185775276042398715649461225599456688647824565024813508760872556769812115312075293940644734931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 446694399786097429021223338185963944624428465765130322929745700791584288970974682759570838073075245687114323270574722341553879315170771608611161021789351962030907857043456 rfl
  have hInt13 : (2449063985148328367109607658221586761611037948874266061956864214484343784223130185775276042398715649461225599456688647824565024813508760872556769812115312075293940644734931 : Int) * 1099511627776 < ((1496047830755 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1353230892360896107779852466179260711278875256940068083348023582361374046710770499426914773606860701076334049367681422661011932710090550780148403495586648037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G019082F01AtanPositive.lo) = N3.frac (1496047830755) 1099511627776 := root129_rdn_cert (1496047830755 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1496047830757 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2449063985149965389669905275882130506087471864971232734291159777785375670756654739524950925663086021756154199881380675238631480577006594261111985392532208067282896756512813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 446694447617972597179485032358803248191159297363272352064393880594342041058264829363733812137217501574281916162143313301587739789496420898629537349480742237953751030693887 rfl
  have hInt17 : (2449063985149965389669905275882130506087471864971232734291159777785375670756654739524950925663086021756154199881380675238631480577006594261111985392532208067282896756512813 : Int) * 1099511627776 ≤ (1496047830757 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1353230844529020939621590772006421407712144425341926054213375402558616294623480352822751799542718445189166456476112831700978072235764901490130027167895257762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G019082F01AtanPositive.hi) = N3.frac (1496047830757) 1099511627776 := root129_rup_cert (1496047830757 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G019082F01AtanValue.lo = N3.frac (1496047830755) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G019082F01AtanValue.hi = N3.frac (1496047830757) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1496047830755 : Int) * 1099511627776 = (1496047830755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G019082F01AtanPositive.lo) = q11EdgeS004G019082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1496047830757 : Int) * 1099511627776 = (1496047830757 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G019082F01AtanPositive.hi) = q11EdgeS004G019082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G019082F01 : EV := ⟨⟨((1157369980743 : Rat) / 549755813888), ((578684990373 : Rat) / 274877906944)⟩, ⟨((1426891466935 : Rat) / 1099511627776), ((178361433367 : Rat) / 137438953472)⟩, ⟨((1496047830755 : Rat) / 1099511627776), ((1496047830757 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G019082F01AtU_exact : edge q11EdgeS004G019082F01U q11EdgeS004G019082Y = q11EdgeS004G019082F01 := by
  refine q11Edge082_exact q11EdgeS004G019082F01U q11EdgeS004G019082Y q11EdgeS004G019082F01LogArgument q11EdgeS004G019082F01AtanArgument q11EdgeS004G019082F01LogValue q11EdgeS004G019082F01AtanValue q11EdgeS004G019082F01
    q11EdgeS004G019082F01LogArgument_exact q11EdgeS004G019082F01AtanArgument_exact q11EdgeS004G019082F01LogValue_exact q11EdgeS004G019082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F01U = N3.frac (820719496344578265349) (229218770443457005000) := rfl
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
  have hInt18 : (0 : Int) * 229218770443457005000 ≤ (820719496344578265349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 820719496344578265349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G019082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (45843754088691401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45843754088691400 rfl
  have hInt22 : (0 : Int) * 45843754088691401 ≤ (35011558558000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35011558558000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G019082F01LogValue.lo = N3.frac (1426891466935) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G019082F01LogValue.hi = N3.frac (178361433367) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1426891466935 : Int) * (1099511627776 : Int) = (1426891466935 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F01LogValue.lo) = N3.frac (1426891466935) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (178361433367 : Int) * (137438953472 : Int) = (178361433367 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F01LogValue.hi) = N3.frac (178361433367) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G019082F01AtanValue.lo = N3.frac (1496047830755) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G019082F01AtanValue.hi = N3.frac (1496047830757) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1426891466935 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (327379839159 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F01LogValue.lo) - (1 : Rat)) = N3.frac (327379839159) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (252028703407098688936219770880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (820719496344578265349 : Int) * (327379839159 : Int) * (252028703407098688936219770880000 : Int) = (268687016707943520951642843001491 : Int) * 229218770443457005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F01LogValue.lo) - (1 : Rat))) = N3.frac (268687016707943520951642843001491) (252028703407098688936219770880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35011558558000000 : Int) * (1496047830755 : Int) * (393794849073591701462843392 : Int) = (409210673687871530088203125 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G019082Y * q11EdgeS004G019082F01AtanValue.lo) = N3.frac (409210673687871530088203125) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (252028703407098688936219770880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (252028703407098688936219770880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((268687016707943520951642843001491 : Int) * 393794849073591701462843392 + (409210673687871530088203125 : Int) * 252028703407098688936219770880000) * (252028703407098688936219770880000 : Int) = (530581847868181300208092843001491 : Int) * 252028703407098688936219770880000 * 393794849073591701462843392 := rfl
  have hBridge57 : ((q11EdgeS004G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F01AtanValue.lo)) = N3.frac (530581847868181300208092843001491) (252028703407098688936219770880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((178361433367 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (40922479895 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F01LogValue.hi) - (1 : Rat)) = N3.frac (40922479895) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6300717585177467223405494272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (820719496344578265349 : Int) * (40922479895 : Int) * (6300717585177467223405494272000 : Int) = (6717175417719106011199685531671 : Int) * 229218770443457005000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F01LogValue.hi) - (1 : Rat))) = N3.frac (6717175417719106011199685531671) (6300717585177467223405494272000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35011558558000000 : Int) * (1496047830757 : Int) * (393794849073591701462843392 : Int) = (409210673688418585690671875 : Int) * 45843754088691401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G019082Y * q11EdgeS004G019082F01AtanValue.hi) = N3.frac (409210673688418585690671875) (393794849073591701462843392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6300717585177467223405494272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (393794849073591701462843392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6300717585177467223405494272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6717175417719106011199685531671 : Int) * 393794849073591701462843392 + (409210673688418585690671875 : Int) * 6300717585177467223405494272000) * (6300717585177467223405494272000 : Int) = (13264546196733803382250435531671 : Int) * 6300717585177467223405494272000 * 393794849073591701462843392 := rfl
  have hBridge77 : ((q11EdgeS004G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F01AtanValue.hi)) = N3.frac (13264546196733803382250435531671) (6300717585177467223405494272000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (252028703407098688936219770880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2314739961486 : Int) * 252028703407098688936219770880000 ≤ (530581847868181300208092843001491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27880661257842579902034677334016 rfl
  have hInt80 : (530581847868181300208092843001491 : Int) * 1099511627776 < ((2314739961486 : Int)+1) * 252028703407098688936219770880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224148042149256109034185093545983 rfl
  have hBridge81 : (rdn ((q11EdgeS004G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F01AtanValue.lo))) = N3.frac (2314739961486) 1099511627776 := root129_rdn_cert (2314739961486 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6300717585177467223405494272000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2314739961492 : Int)-1) * 6300717585177467223405494272000 < (13264546196733803382250435531671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1377098275162212465428131741695 rfl
  have hInt84 : (13264546196733803382250435531671 : Int) * 1099511627776 ≤ (2314739961492 : Int) * 6300717585177467223405494272000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4923619310015254757977362530304 rfl
  have hBridge85 : (rup ((q11EdgeS004G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F01AtanValue.hi))) = N3.frac (2314739961492) 1099511627776 := root129_rup_cert (2314739961492 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G019082F01.g.lo = N3.frac (1157369980743) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2314739961486 : Int) * 549755813888 = (1157369980743 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F01AtanValue.lo))) = q11EdgeS004G019082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G019082F01.g.hi = N3.frac (578684990373) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2314739961492 : Int) * 274877906944 = (578684990373 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G019082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F01AtanValue.hi))) = q11EdgeS004G019082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G019082F01.l.lo = N3.frac (1426891466935) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1426891466935 : Int) * 1099511627776 = (1426891466935 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F01LogValue.lo) = q11EdgeS004G019082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G019082F01.l.hi = N3.frac (178361433367) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (178361433367 : Int) * 137438953472 = (178361433367 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F01LogValue.hi) = q11EdgeS004G019082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G019082F01.a.lo = N3.frac (1496047830755) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1496047830755 : Int) * 1099511627776 = (1496047830755 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G019082F01AtanValue.lo = q11EdgeS004G019082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G019082F01.a.hi = N3.frac (1496047830757) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1496047830757 : Int) * 1099511627776 = (1496047830757 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G019082F01AtanValue.hi = q11EdgeS004G019082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G019082F01_exact : edge (q11EdgeS004G019082X + frequencyEdge 1) q11EdgeS004G019082Y = q11EdgeS004G019082F01 := by
  rw [q11EdgeS004G019082F01U_exact]
  exact q11EdgeS004G019082F01AtU_exact

end Li2Lean.P0.Q11Data
end
