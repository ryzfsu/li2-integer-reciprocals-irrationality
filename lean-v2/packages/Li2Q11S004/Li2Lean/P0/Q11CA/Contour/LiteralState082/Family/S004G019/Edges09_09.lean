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
def q11EdgeS004G019082F00U : Rat := ((591500725901121260349 : Rat) / 229218770443457005000)
def q11EdgeS004G019082F00LogArgument : Rat := ((380518339558059959414814031902970239601801 : Rat) / 52541244723610238664621815283570025000000)
def q11EdgeS004G019082F00AtanArgument : Rat := ((591500725901121260349 : Rat) / 175057792790000000000)
theorem q11EdgeS004G019082F00U_exact : q11EdgeS004G019082X + frequencyEdge 0 = q11EdgeS004G019082F00U := by
  have hBridge1 : q11EdgeS004G019082X = N3.frac (476891340679392757849) (229218770443457005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((476891340679392757849 : Int) * 2 + (1 : Int) * 229218770443457005000) * (229218770443457005000 : Int) = (591500725901121260349 : Int) * 229218770443457005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G019082X + frequencyEdge 0) = N3.frac (591500725901121260349) (229218770443457005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G019082F00U = N3.frac (591500725901121260349) (229218770443457005000) := rfl
  have hInt9 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (591500725901121260349 : Int) * 229218770443457005000 = (591500725901121260349 : Int) * 229218770443457005000 := rfl
  have hBridge12 : (q11EdgeS004G019082X + frequencyEdge 0) = q11EdgeS004G019082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G019082F00LogArgument_exact : q11EdgeS004G019082F00U ^ 2 + q11EdgeS004G019082Y ^ 2 = q11EdgeS004G019082F00LogArgument := by
  have hBridge1 : q11EdgeS004G019082F00U = N3.frac (591500725901121260349) (229218770443457005000) := rfl
  have hInt2 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (591500725901121260349 : Int) * (591500725901121260349 : Int) * (52541244723610238664621815283570025000000 : Int) = (349873108741553383430714031902970239601801 : Int) * 229218770443457005000 * 229218770443457005000 := rfl
  have hBridge6 : (q11EdgeS004G019082F00U * q11EdgeS004G019082F00U) = N3.frac (349873108741553383430714031902970239601801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F00U ^ 2) = (q11EdgeS004G019082F00U * q11EdgeS004G019082F00U) := pow_two q11EdgeS004G019082F00U
  have hBridge8 : (q11EdgeS004G019082F00U ^ 2) = N3.frac (349873108741553383430714031902970239601801) (52541244723610238664621815283570025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((349873108741553383430714031902970239601801 : Int) * 2101649788944409546584872611342801 + (1225809232660263039364000000000000 : Int) * 52541244723610238664621815283570025000000) * (52541244723610238664621815283570025000000 : Int) = (380518339558059959414814031902970239601801 : Int) * 52541244723610238664621815283570025000000 * 2101649788944409546584872611342801 := rfl
  have hBridge21 : ((q11EdgeS004G019082F00U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = N3.frac (380518339558059959414814031902970239601801) (52541244723610238664621815283570025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G019082F00LogArgument = N3.frac (380518339558059959414814031902970239601801) (52541244723610238664621815283570025000000) := rfl
  have hInt23 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (380518339558059959414814031902970239601801 : Int) * 52541244723610238664621815283570025000000 = (380518339558059959414814031902970239601801 : Int) * 52541244723610238664621815283570025000000 := rfl
  have hBridge26 : ((q11EdgeS004G019082F00U ^ 2) + (q11EdgeS004G019082Y ^ 2)) = q11EdgeS004G019082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G019082F00AtanArgument_exact : q11EdgeS004G019082F00U / q11EdgeS004G019082Y = q11EdgeS004G019082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G019082F00U = N3.frac (591500725901121260349) (229218770443457005000) := rfl
  have hBridge2 : q11EdgeS004G019082Y = N3.frac (35011558558000000) (45843754088691401) := rfl
  have hInt3 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (35011558558000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (591500725901121260349 : Int) * 45843754088691401 * (175057792790000000000 : Int) = (591500725901121260349 : Int) * 229218770443457005000 * (35011558558000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G019082F00U / q11EdgeS004G019082Y) = N3.frac (591500725901121260349) (175057792790000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G019082F00AtanArgument = N3.frac (591500725901121260349) (175057792790000000000) := rfl
  have hInt10 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (591500725901121260349 : Int) * 175057792790000000000 = (591500725901121260349 : Int) * 175057792790000000000 := rfl
  have hBridge13 : (q11EdgeS004G019082F00U / q11EdgeS004G019082Y) = q11EdgeS004G019082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G019082F00LogK : Int := 3
def q11EdgeS004G019082F00LogDown : Rat := ((995371210577 : Rat) / 1099511627776)
def q11EdgeS004G019082F00LogUp : Rat := ((497685605289 : Rat) / 549755813888)
def q11EdgeS004G019082F00LogY : Rat := ((-104140417199 : Rat) / 2094882838353)
theorem q11EdgeS004G019082F00LogK_exact : logRed q11EdgeS004G019082F00LogArgument = q11EdgeS004G019082F00LogK := by
  have hBridge1 : q11EdgeS004G019082F00LogArgument = N3.frac (380518339558059959414814031902970239601801) (52541244723610238664621815283570025000000) := rfl
  have hInt2 : (52541244723610238664621815283570025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9713152910773943985448080459861708361799 : Int) * 380518339558059959414814031902970239601801 + (70345360809854726021146763630309944272552 : Int) * 52541244723610238664621815283570025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G019082F00LogArgument.num = (380518339558059959414814031902970239601801 : Int) ∧ q11EdgeS004G019082F00LogArgument.den = (52541244723610238664621815283570025000000 : Nat) := N3.canonical hInt2 (-9713152910773943985448080459861708361799) (70345360809854726021146763630309944272552) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 380518339558059959414814031902970239601801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (380518339558059959414814031902970239601801 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 380518339558059959414814031902970239601801 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 52541244723610238664621815283570025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (52541244723610238664621815283570025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 52541244723610238664621815283570025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (420329957788881909316974522268560200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (380518339558059959414814031902970239601801 : Int) * 1 * (420329957788881909316974522268560200000000 : Int) = (380518339558059959414814031902970239601801 : Int) * 52541244723610238664621815283570025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G019082F00LogArgument / pow2z (3 : Int)) = N3.frac (380518339558059959414814031902970239601801) (420329957788881909316974522268560200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (420329957788881909316974522268560200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420329957788881909316974522268560199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (380518339558059959414814031902970239601801 : Int) * 3 ≤ (4 : Int) * 420329957788881909316974522268560200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 539764812481347759023455993365330081194597 rfl
  have hBridge42 : (q11EdgeS004G019082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (420329957788881909316974522268560200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420329957788881909316974522268560199999999 rfl
  have hInt45 : (2 : Int) * 420329957788881909316974522268560200000000 ≤ (380518339558059959414814031902970239601801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300895103096416059610493051171790318805403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G019082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 135 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G019082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G019082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 380518339558059959414814031902970239601801 : Int) - (Nat.log2 52541244723610238664621815283570025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G019082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G019082F00LogDown_exact : rdn (q11EdgeS004G019082F00LogArgument / pow2z q11EdgeS004G019082F00LogK) = q11EdgeS004G019082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G019082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G019082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F00LogArgument = N3.frac (380518339558059959414814031902970239601801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (420329957788881909316974522268560200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (380518339558059959414814031902970239601801 : Int) * 1 * (420329957788881909316974522268560200000000 : Int) = (380518339558059959414814031902970239601801 : Int) * 52541244723610238664621815283570025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F00LogArgument / pow2z q11EdgeS004G019082F00LogK) = N3.frac (380518339558059959414814031902970239601801) (420329957788881909316974522268560200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (420329957788881909316974522268560200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (995371210577 : Int) * 420329957788881909316974522268560200000000 ≤ (380518339558059959414814031902970239601801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4502168658607180437392453059720171224576 rfl
  have hInt18 : (380518339558059959414814031902970239601801 : Int) * 1099511627776 < ((995371210577 : Int)+1) * 420329957788881909316974522268560200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 415827789130274728879582069208840028775423 rfl
  have hBridge19 : (rdn (q11EdgeS004G019082F00LogArgument / pow2z q11EdgeS004G019082F00LogK)) = N3.frac (995371210577) 1099511627776 := root129_rdn_cert (995371210577 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082F00LogDown = N3.frac (995371210577) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995371210577 : Int) * 1099511627776 = (995371210577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G019082F00LogArgument / pow2z q11EdgeS004G019082F00LogK)) = q11EdgeS004G019082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082F00LogUp_exact : rup (q11EdgeS004G019082F00LogArgument / pow2z q11EdgeS004G019082F00LogK) = q11EdgeS004G019082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G019082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G019082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G019082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F00LogArgument = N3.frac (380518339558059959414814031902970239601801) (52541244723610238664621815283570025000000) := rfl
  have hInt10 : (52541244723610238664621815283570025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (420329957788881909316974522268560200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (380518339558059959414814031902970239601801 : Int) * 1 * (420329957788881909316974522268560200000000 : Int) = (380518339558059959414814031902970239601801 : Int) * 52541244723610238664621815283570025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F00LogArgument / pow2z q11EdgeS004G019082F00LogK) = N3.frac (380518339558059959414814031902970239601801) (420329957788881909316974522268560200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (420329957788881909316974522268560200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((995371210578 : Int)-1) * 420329957788881909316974522268560200000000 < (380518339558059959414814031902970239601801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4502168658607180437392453059720171224575 rfl
  have hInt18 : (380518339558059959414814031902970239601801 : Int) * 1099511627776 ≤ (995371210578 : Int) * 420329957788881909316974522268560200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 415827789130274728879582069208840028775424 rfl
  have hBridge19 : (rup (q11EdgeS004G019082F00LogArgument / pow2z q11EdgeS004G019082F00LogK)) = N3.frac (995371210578) 1099511627776 := root129_rup_cert (995371210578 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G019082F00LogUp = N3.frac (497685605289) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995371210578 : Int) * 549755813888 = (497685605289 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G019082F00LogArgument / pow2z q11EdgeS004G019082F00LogK)) = q11EdgeS004G019082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G019082F00LogY_exact : logCoordinate q11EdgeS004G019082F00LogDown = q11EdgeS004G019082F00LogY := by
  have hBridge1 : q11EdgeS004G019082F00LogDown = N3.frac (995371210577) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((995371210577 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-104140417199 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G019082F00LogDown - (1 : Rat)) = N3.frac (-104140417199) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((995371210577 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2094882838353 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G019082F00LogDown + (1 : Rat)) = N3.frac (2094882838353) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-104140417199 : Int) * 1099511627776 * (2094882838353 : Int) = (-104140417199 : Int) * 1099511627776 * (2094882838353 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G019082F00LogDown - (1 : Rat)) / (q11EdgeS004G019082F00LogDown + (1 : Rat))) = N3.frac (-104140417199) (2094882838353) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G019082F00LogDown = ((q11EdgeS004G019082F00LogDown - (1 : Rat)) / (q11EdgeS004G019082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G019082F00LogDown = N3.frac (-104140417199) (2094882838353) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G019082F00LogY = N3.frac (-104140417199) (2094882838353) := rfl
  have hInt23 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-104140417199 : Int) * 2094882838353 = (-104140417199 : Int) * 2094882838353 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G019082F00LogDown = q11EdgeS004G019082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G019082F00LogH0 : Rat := ((89602105480772478268101172280849081843140832568505580883634051448688402392957575412200065645452497638766173233398686234760724 : Rat) / 89528246623023716275282238159543218230490595585944357092699424291451072259202226352822571480596472735986413590713527047612695)
def q11EdgeS004G019082F00LogH1 : Rat := ((6810264201215492306469001894830638015009549520257083959104498730433161435604190506752936959408625629 : Rat) / 20400490107148026426194479407792380443120523000448640386707119736812238990111670042894899334137148855)
def q11EdgeS004G019082F00LogH2 : Rat := ((931362030233556287761052165206451812616289572051382582675123706566994422944 : Rat) / 4648588711496296713593421610547025854715028389529337011765087762143132139095)
def q11EdgeS004G019082F00LogH3 : Rat := ((212259569609564639207471672591948571672920176413175 : Rat) / 1482960833451294238443348823936153284851761585629837)
def q11EdgeS004G019082F00LogH4 : Rat := ((5374609134348285864481012 : Rat) / 48273875170685136805278699)
def q11EdgeS004G019082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082F00LogP1 : Rat := ((10845226494381775005601 : Rat) / 4388534106425921527752609)
def q11EdgeS004G019082F00LogP2 : Rat := ((117618937714440404847127679340689643581371201 : Rat) / 19259231603263561538225309401768224478594306306881)
def q11EdgeS004G019082F00LogP3 : Rat := ((1275604019541688855636869283485476652129157914599279977961035096801 : Rat) / 84519794754478122065334938373582288267545970718715218395728868402602402529)
def q11EdgeS004G019082F00LogP4 : Rat := ((13834214509073411446362702372785253103014337630990664601728307524746701176334959352182401 : Rat) / 370918001948145935021717807414406917147645872735429825212856722487495254365666728052634533347948161)
def q11EdgeS004G019082F00LogP5 : Rat := ((150035189722763722530742576827022589734754391730854652584386565006666021276229289272403204441063637473348628001 : Rat) / 1627786302236794841368767966537149422372556283380806492594534987117292222894585933687683117829026777017934792558427764502049)
def q11EdgeS004G019082F00LogP6 : Rat := ((1627165614670913323889229341504629702490676483786458778478761128622868710535098651310926037934853805256189177565780564437307440433601 : Rat) / 7143595705339107478175163739910187307284057362752914903270738255870831469694447226536096298202550847335077324244248549112182819851708866122945595841)
theorem q11EdgeS004G019082F00LogH6_exact : hsum (q11EdgeS004G019082F00LogY ^ 2) 6 0 = q11EdgeS004G019082F00LogH6 := by
  have hBridge1 : q11EdgeS004G019082F00LogY = N3.frac (-104140417199) (2094882838353) := rfl
  have hInt2 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104140417199 : Int) * (-104140417199 : Int) * (4388534106425921527752609 : Int) = (10845226494381775005601 : Int) * 2094882838353 * 2094882838353 := rfl
  have hBridge6 : (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) = N3.frac (10845226494381775005601) (4388534106425921527752609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F00LogY ^ 2) = (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) := pow_two q11EdgeS004G019082F00LogY
  have hBridge8 : (q11EdgeS004G019082F00LogY ^ 2) = N3.frac (10845226494381775005601) (4388534106425921527752609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G019082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G019082F00LogH5_exact : hsum (q11EdgeS004G019082F00LogY ^ 2) 5 1 = q11EdgeS004G019082F00LogH5 := by
  have hBridge1 : q11EdgeS004G019082F00LogY = N3.frac (-104140417199) (2094882838353) := rfl
  have hInt2 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104140417199 : Int) * (-104140417199 : Int) * (4388534106425921527752609 : Int) = (10845226494381775005601 : Int) * 2094882838353 * 2094882838353 := rfl
  have hBridge6 : (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) = N3.frac (10845226494381775005601) (4388534106425921527752609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F00LogY ^ 2) = (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) := pow_two q11EdgeS004G019082F00LogY
  have hBridge8 : (q11EdgeS004G019082F00LogY ^ 2) = N3.frac (10845226494381775005601) (4388534106425921527752609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10845226494381775005601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4388534106425921527752609 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G019082F00LogY ^ 2) * q11EdgeS004G019082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082F00LogY ^ 2) * q11EdgeS004G019082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G019082F00LogY ^ 2) * q11EdgeS004G019082F00LogH6)) = q11EdgeS004G019082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F00LogY ^ 2) 5 0 q11EdgeS004G019082F00LogH6 q11EdgeS004G019082F00LogH5 q11EdgeS004G019082F00LogH6_exact hBridge32
theorem q11EdgeS004G019082F00LogH4_exact : hsum (q11EdgeS004G019082F00LogY ^ 2) 4 2 = q11EdgeS004G019082F00LogH4 := by
  have hBridge1 : q11EdgeS004G019082F00LogY = N3.frac (-104140417199) (2094882838353) := rfl
  have hInt2 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104140417199 : Int) * (-104140417199 : Int) * (4388534106425921527752609 : Int) = (10845226494381775005601 : Int) * 2094882838353 * 2094882838353 := rfl
  have hBridge6 : (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) = N3.frac (10845226494381775005601) (4388534106425921527752609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F00LogY ^ 2) = (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) := pow_two q11EdgeS004G019082F00LogY
  have hBridge8 : (q11EdgeS004G019082F00LogY ^ 2) = N3.frac (10845226494381775005601) (4388534106425921527752609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F00LogH4 = N3.frac (5374609134348285864481012) (48273875170685136805278699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48273875170685136805278699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10845226494381775005601 : Int) * (1 : Int) * (48273875170685136805278699 : Int) = (10845226494381775005601 : Int) * 4388534106425921527752609 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G019082F00LogY ^ 2) * q11EdgeS004G019082F00LogH5) = N3.frac (10845226494381775005601) (48273875170685136805278699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48273875170685136805278699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48273875170685136805278699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48273875170685136805278699 + (10845226494381775005601 : Int) * 9) * (48273875170685136805278699 : Int) = (5374609134348285864481012 : Int) * 9 * 48273875170685136805278699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082F00LogY ^ 2) * q11EdgeS004G019082F00LogH5)) = N3.frac (5374609134348285864481012) (48273875170685136805278699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48273875170685136805278699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48273875170685136805278699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5374609134348285864481012 : Int) * 48273875170685136805278699 = (5374609134348285864481012 : Int) * 48273875170685136805278699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G019082F00LogY ^ 2) * q11EdgeS004G019082F00LogH5)) = q11EdgeS004G019082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F00LogY ^ 2) 4 1 q11EdgeS004G019082F00LogH5 q11EdgeS004G019082F00LogH4 q11EdgeS004G019082F00LogH5_exact hBridge32
theorem q11EdgeS004G019082F00LogH3_exact : hsum (q11EdgeS004G019082F00LogY ^ 2) 3 3 = q11EdgeS004G019082F00LogH3 := by
  have hBridge1 : q11EdgeS004G019082F00LogY = N3.frac (-104140417199) (2094882838353) := rfl
  have hInt2 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104140417199 : Int) * (-104140417199 : Int) * (4388534106425921527752609 : Int) = (10845226494381775005601 : Int) * 2094882838353 * 2094882838353 := rfl
  have hBridge6 : (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) = N3.frac (10845226494381775005601) (4388534106425921527752609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F00LogY ^ 2) = (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) := pow_two q11EdgeS004G019082F00LogY
  have hBridge8 : (q11EdgeS004G019082F00LogY ^ 2) = N3.frac (10845226494381775005601) (4388534106425921527752609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F00LogH3 = N3.frac (212259569609564639207471672591948571672920176413175) (1482960833451294238443348823936153284851761585629837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F00LogH4 = N3.frac (5374609134348285864481012) (48273875170685136805278699) := rfl
  have hInt19 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48273875170685136805278699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211851547635899176920478403419450469264537369375691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10845226494381775005601 : Int) * (5374609134348285864481012 : Int) * (211851547635899176920478403419450469264537369375691 : Int) = (58288853380780326713324167499728915483258148212 : Int) * 4388534106425921527752609 * 48273875170685136805278699 := rfl
  have hBridge23 : ((q11EdgeS004G019082F00LogY ^ 2) * q11EdgeS004G019082F00LogH4) = N3.frac (58288853380780326713324167499728915483258148212) (211851547635899176920478403419450469264537369375691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211851547635899176920478403419450469264537369375691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1482960833451294238443348823936153284851761585629837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 211851547635899176920478403419450469264537369375691 + (58288853380780326713324167499728915483258148212 : Int) * 7) * (1482960833451294238443348823936153284851761585629837 : Int) = (212259569609564639207471672591948571672920176413175 : Int) * 7 * 211851547635899176920478403419450469264537369375691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082F00LogY ^ 2) * q11EdgeS004G019082F00LogH4)) = N3.frac (212259569609564639207471672591948571672920176413175) (1482960833451294238443348823936153284851761585629837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1482960833451294238443348823936153284851761585629837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1482960833451294238443348823936153284851761585629837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212259569609564639207471672591948571672920176413175 : Int) * 1482960833451294238443348823936153284851761585629837 = (212259569609564639207471672591948571672920176413175 : Int) * 1482960833451294238443348823936153284851761585629837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G019082F00LogY ^ 2) * q11EdgeS004G019082F00LogH4)) = q11EdgeS004G019082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F00LogY ^ 2) 3 2 q11EdgeS004G019082F00LogH4 q11EdgeS004G019082F00LogH3 q11EdgeS004G019082F00LogH4_exact hBridge32
theorem q11EdgeS004G019082F00LogH2_exact : hsum (q11EdgeS004G019082F00LogY ^ 2) 2 4 = q11EdgeS004G019082F00LogH2 := by
  have hBridge1 : q11EdgeS004G019082F00LogY = N3.frac (-104140417199) (2094882838353) := rfl
  have hInt2 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104140417199 : Int) * (-104140417199 : Int) * (4388534106425921527752609 : Int) = (10845226494381775005601 : Int) * 2094882838353 * 2094882838353 := rfl
  have hBridge6 : (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) = N3.frac (10845226494381775005601) (4388534106425921527752609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F00LogY ^ 2) = (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) := pow_two q11EdgeS004G019082F00LogY
  have hBridge8 : (q11EdgeS004G019082F00LogY ^ 2) = N3.frac (10845226494381775005601) (4388534106425921527752609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F00LogH2 = N3.frac (931362030233556287761052165206451812616289572051382582675123706566994422944) (4648588711496296713593421610547025854715028389529337011765087762143132139095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F00LogH3 = N3.frac (212259569609564639207471672591948571672920176413175) (1482960833451294238443348823936153284851761585629837) := rfl
  have hInt19 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1482960833451294238443348823936153284851761585629837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (929717742299259342718684322109405170943005677905867402353017552428626427819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10845226494381775005601 : Int) * (212259569609564639207471672591948571672920176413175 : Int) * (929717742299259342718684322109405170943005677905867402353017552428626427819 : Int) = (328857586859389008473568619409328334656778829103036064421230827673599025 : Int) * 4388534106425921527752609 * 1482960833451294238443348823936153284851761585629837 := rfl
  have hBridge23 : ((q11EdgeS004G019082F00LogY ^ 2) * q11EdgeS004G019082F00LogH3) = N3.frac (328857586859389008473568619409328334656778829103036064421230827673599025) (929717742299259342718684322109405170943005677905867402353017552428626427819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (929717742299259342718684322109405170943005677905867402353017552428626427819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4648588711496296713593421610547025854715028389529337011765087762143132139095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 929717742299259342718684322109405170943005677905867402353017552428626427819 + (328857586859389008473568619409328334656778829103036064421230827673599025 : Int) * 5) * (4648588711496296713593421610547025854715028389529337011765087762143132139095 : Int) = (931362030233556287761052165206451812616289572051382582675123706566994422944 : Int) * 5 * 929717742299259342718684322109405170943005677905867402353017552428626427819 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082F00LogY ^ 2) * q11EdgeS004G019082F00LogH3)) = N3.frac (931362030233556287761052165206451812616289572051382582675123706566994422944) (4648588711496296713593421610547025854715028389529337011765087762143132139095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4648588711496296713593421610547025854715028389529337011765087762143132139095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4648588711496296713593421610547025854715028389529337011765087762143132139095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (931362030233556287761052165206451812616289572051382582675123706566994422944 : Int) * 4648588711496296713593421610547025854715028389529337011765087762143132139095 = (931362030233556287761052165206451812616289572051382582675123706566994422944 : Int) * 4648588711496296713593421610547025854715028389529337011765087762143132139095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G019082F00LogY ^ 2) * q11EdgeS004G019082F00LogH3)) = q11EdgeS004G019082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F00LogY ^ 2) 2 3 q11EdgeS004G019082F00LogH3 q11EdgeS004G019082F00LogH2 q11EdgeS004G019082F00LogH3_exact hBridge32
theorem q11EdgeS004G019082F00LogH1_exact : hsum (q11EdgeS004G019082F00LogY ^ 2) 1 5 = q11EdgeS004G019082F00LogH1 := by
  have hBridge1 : q11EdgeS004G019082F00LogY = N3.frac (-104140417199) (2094882838353) := rfl
  have hInt2 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104140417199 : Int) * (-104140417199 : Int) * (4388534106425921527752609 : Int) = (10845226494381775005601 : Int) * 2094882838353 * 2094882838353 := rfl
  have hBridge6 : (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) = N3.frac (10845226494381775005601) (4388534106425921527752609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F00LogY ^ 2) = (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) := pow_two q11EdgeS004G019082F00LogY
  have hBridge8 : (q11EdgeS004G019082F00LogY ^ 2) = N3.frac (10845226494381775005601) (4388534106425921527752609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F00LogH1 = N3.frac (6810264201215492306469001894830638015009549520257083959104498730433161435604190506752936959408625629) (20400490107148026426194479407792380443120523000448640386707119736812238990111670042894899334137148855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F00LogH2 = N3.frac (931362030233556287761052165206451812616289572051382582675123706566994422944) (4648588711496296713593421610547025854715028389529337011765087762143132139095) := rfl
  have hInt19 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4648588711496296713593421610547025854715028389529337011765087762143132139095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20400490107148026426194479407792380443120523000448640386707119736812238990111670042894899334137148855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10845226494381775005601 : Int) * (931362030233556287761052165206451812616289572051382582675123706566994422944 : Int) * (20400490107148026426194479407792380443120523000448640386707119736812238990111670042894899334137148855 : Int) = (10100832166150164404175425566511200636041853440870496868792151495748438900300492454637181362909344 : Int) * 4388534106425921527752609 * 4648588711496296713593421610547025854715028389529337011765087762143132139095 := rfl
  have hBridge23 : ((q11EdgeS004G019082F00LogY ^ 2) * q11EdgeS004G019082F00LogH2) = N3.frac (10100832166150164404175425566511200636041853440870496868792151495748438900300492454637181362909344) (20400490107148026426194479407792380443120523000448640386707119736812238990111670042894899334137148855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20400490107148026426194479407792380443120523000448640386707119736812238990111670042894899334137148855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20400490107148026426194479407792380443120523000448640386707119736812238990111670042894899334137148855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20400490107148026426194479407792380443120523000448640386707119736812238990111670042894899334137148855 + (10100832166150164404175425566511200636041853440870496868792151495748438900300492454637181362909344 : Int) * 3) * (20400490107148026426194479407792380443120523000448640386707119736812238990111670042894899334137148855 : Int) = (6810264201215492306469001894830638015009549520257083959104498730433161435604190506752936959408625629 : Int) * 3 * 20400490107148026426194479407792380443120523000448640386707119736812238990111670042894899334137148855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082F00LogY ^ 2) * q11EdgeS004G019082F00LogH2)) = N3.frac (6810264201215492306469001894830638015009549520257083959104498730433161435604190506752936959408625629) (20400490107148026426194479407792380443120523000448640386707119736812238990111670042894899334137148855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20400490107148026426194479407792380443120523000448640386707119736812238990111670042894899334137148855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20400490107148026426194479407792380443120523000448640386707119736812238990111670042894899334137148855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6810264201215492306469001894830638015009549520257083959104498730433161435604190506752936959408625629 : Int) * 20400490107148026426194479407792380443120523000448640386707119736812238990111670042894899334137148855 = (6810264201215492306469001894830638015009549520257083959104498730433161435604190506752936959408625629 : Int) * 20400490107148026426194479407792380443120523000448640386707119736812238990111670042894899334137148855 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G019082F00LogY ^ 2) * q11EdgeS004G019082F00LogH2)) = q11EdgeS004G019082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F00LogY ^ 2) 1 4 q11EdgeS004G019082F00LogH2 q11EdgeS004G019082F00LogH1 q11EdgeS004G019082F00LogH2_exact hBridge32
theorem q11EdgeS004G019082F00LogH0_exact : hsum (q11EdgeS004G019082F00LogY ^ 2) 0 6 = q11EdgeS004G019082F00LogH0 := by
  have hBridge1 : q11EdgeS004G019082F00LogY = N3.frac (-104140417199) (2094882838353) := rfl
  have hInt2 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104140417199 : Int) * (-104140417199 : Int) * (4388534106425921527752609 : Int) = (10845226494381775005601 : Int) * 2094882838353 * 2094882838353 := rfl
  have hBridge6 : (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) = N3.frac (10845226494381775005601) (4388534106425921527752609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F00LogY ^ 2) = (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) := pow_two q11EdgeS004G019082F00LogY
  have hBridge8 : (q11EdgeS004G019082F00LogY ^ 2) = N3.frac (10845226494381775005601) (4388534106425921527752609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G019082F00LogH0 = N3.frac (89602105480772478268101172280849081843140832568505580883634051448688402392957575412200065645452497638766173233398686234760724) (89528246623023716275282238159543218230490595585944357092699424291451072259202226352822571480596472735986413590713527047612695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G019082F00LogH1 = N3.frac (6810264201215492306469001894830638015009549520257083959104498730433161435604190506752936959408625629) (20400490107148026426194479407792380443120523000448640386707119736812238990111670042894899334137148855) := rfl
  have hInt19 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20400490107148026426194479407792380443120523000448640386707119736812238990111670042894899334137148855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (89528246623023716275282238159543218230490595585944357092699424291451072259202226352822571480596472735986413590713527047612695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10845226494381775005601 : Int) * (6810264201215492306469001894830638015009549520257083959104498730433161435604190506752936959408625629 : Int) * (89528246623023716275282238159543218230490595585944357092699424291451072259202226352822571480596472735986413590713527047612695 : Int) = (73858857748761992818934121305863612650236982561223790934627157237330133755349059377494164856024902779759642685159187148029 : Int) * 4388534106425921527752609 * 20400490107148026426194479407792380443120523000448640386707119736812238990111670042894899334137148855 := rfl
  have hBridge23 : ((q11EdgeS004G019082F00LogY ^ 2) * q11EdgeS004G019082F00LogH1) = N3.frac (73858857748761992818934121305863612650236982561223790934627157237330133755349059377494164856024902779759642685159187148029) (89528246623023716275282238159543218230490595585944357092699424291451072259202226352822571480596472735986413590713527047612695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89528246623023716275282238159543218230490595585944357092699424291451072259202226352822571480596472735986413590713527047612695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89528246623023716275282238159543218230490595585944357092699424291451072259202226352822571480596472735986413590713527047612695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 89528246623023716275282238159543218230490595585944357092699424291451072259202226352822571480596472735986413590713527047612695 + (73858857748761992818934121305863612650236982561223790934627157237330133755349059377494164856024902779759642685159187148029 : Int) * 1) * (89528246623023716275282238159543218230490595585944357092699424291451072259202226352822571480596472735986413590713527047612695 : Int) = (89602105480772478268101172280849081843140832568505580883634051448688402392957575412200065645452497638766173233398686234760724 : Int) * 1 * 89528246623023716275282238159543218230490595585944357092699424291451072259202226352822571480596472735986413590713527047612695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082F00LogY ^ 2) * q11EdgeS004G019082F00LogH1)) = N3.frac (89602105480772478268101172280849081843140832568505580883634051448688402392957575412200065645452497638766173233398686234760724) (89528246623023716275282238159543218230490595585944357092699424291451072259202226352822571480596472735986413590713527047612695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89528246623023716275282238159543218230490595585944357092699424291451072259202226352822571480596472735986413590713527047612695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89528246623023716275282238159543218230490595585944357092699424291451072259202226352822571480596472735986413590713527047612695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89602105480772478268101172280849081843140832568505580883634051448688402392957575412200065645452497638766173233398686234760724 : Int) * 89528246623023716275282238159543218230490595585944357092699424291451072259202226352822571480596472735986413590713527047612695 = (89602105480772478268101172280849081843140832568505580883634051448688402392957575412200065645452497638766173233398686234760724 : Int) * 89528246623023716275282238159543218230490595585944357092699424291451072259202226352822571480596472735986413590713527047612695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G019082F00LogY ^ 2) * q11EdgeS004G019082F00LogH1)) = q11EdgeS004G019082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G019082F00LogY ^ 2) 0 5 q11EdgeS004G019082F00LogH1 q11EdgeS004G019082F00LogH0 q11EdgeS004G019082F00LogH1_exact hBridge32
theorem q11EdgeS004G019082F00LogP0_exact : (q11EdgeS004G019082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G019082F00LogP0 := by
  have hBridge1 : q11EdgeS004G019082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G019082F00LogP1_exact : (q11EdgeS004G019082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G019082F00LogP1 := by
  have hBridge1 : q11EdgeS004G019082F00LogP1 = N3.frac (10845226494381775005601) (4388534106425921527752609) := rfl
  have hBridge2 : q11EdgeS004G019082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082F00LogY = N3.frac (-104140417199) (2094882838353) := rfl
  have hInt4 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104140417199 : Int) * (-104140417199 : Int) * (4388534106425921527752609 : Int) = (10845226494381775005601 : Int) * 2094882838353 * 2094882838353 := rfl
  have hBridge8 : (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) = N3.frac (10845226494381775005601) (4388534106425921527752609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F00LogY ^ 2) = (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) := pow_two q11EdgeS004G019082F00LogY
  have hBridge10 : (q11EdgeS004G019082F00LogY ^ 2) = N3.frac (10845226494381775005601) (4388534106425921527752609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10845226494381775005601 : Int) * (4388534106425921527752609 : Int) = (10845226494381775005601 : Int) * 1 * 4388534106425921527752609 := rfl
  have hBridge15 : (q11EdgeS004G019082F00LogP0 * (q11EdgeS004G019082F00LogY ^ 2)) = N3.frac (10845226494381775005601) (4388534106425921527752609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10845226494381775005601 : Int) * 4388534106425921527752609 = (10845226494381775005601 : Int) * 4388534106425921527752609 := rfl
  have hBridge19 : (q11EdgeS004G019082F00LogP0 * (q11EdgeS004G019082F00LogY ^ 2)) = q11EdgeS004G019082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F00LogY ^ 2) 0 q11EdgeS004G019082F00LogP0 q11EdgeS004G019082F00LogP1 q11EdgeS004G019082F00LogP0_exact hBridge19
theorem q11EdgeS004G019082F00LogP2_exact : (q11EdgeS004G019082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G019082F00LogP2 := by
  have hBridge1 : q11EdgeS004G019082F00LogP2 = N3.frac (117618937714440404847127679340689643581371201) (19259231603263561538225309401768224478594306306881) := rfl
  have hBridge2 : q11EdgeS004G019082F00LogP1 = N3.frac (10845226494381775005601) (4388534106425921527752609) := rfl
  have hBridge3 : q11EdgeS004G019082F00LogY = N3.frac (-104140417199) (2094882838353) := rfl
  have hInt4 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104140417199 : Int) * (-104140417199 : Int) * (4388534106425921527752609 : Int) = (10845226494381775005601 : Int) * 2094882838353 * 2094882838353 := rfl
  have hBridge8 : (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) = N3.frac (10845226494381775005601) (4388534106425921527752609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F00LogY ^ 2) = (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) := pow_two q11EdgeS004G019082F00LogY
  have hBridge10 : (q11EdgeS004G019082F00LogY ^ 2) = N3.frac (10845226494381775005601) (4388534106425921527752609) := hBridge9.trans hBridge8
  have hInt11 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19259231603263561538225309401768224478594306306881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10845226494381775005601 : Int) * (10845226494381775005601 : Int) * (19259231603263561538225309401768224478594306306881 : Int) = (117618937714440404847127679340689643581371201 : Int) * 4388534106425921527752609 * 4388534106425921527752609 := rfl
  have hBridge15 : (q11EdgeS004G019082F00LogP1 * (q11EdgeS004G019082F00LogY ^ 2)) = N3.frac (117618937714440404847127679340689643581371201) (19259231603263561538225309401768224478594306306881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19259231603263561538225309401768224478594306306881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19259231603263561538225309401768224478594306306881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117618937714440404847127679340689643581371201 : Int) * 19259231603263561538225309401768224478594306306881 = (117618937714440404847127679340689643581371201 : Int) * 19259231603263561538225309401768224478594306306881 := rfl
  have hBridge19 : (q11EdgeS004G019082F00LogP1 * (q11EdgeS004G019082F00LogY ^ 2)) = q11EdgeS004G019082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F00LogY ^ 2) 1 q11EdgeS004G019082F00LogP1 q11EdgeS004G019082F00LogP2 q11EdgeS004G019082F00LogP1_exact hBridge19
theorem q11EdgeS004G019082F00LogP3_exact : (q11EdgeS004G019082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G019082F00LogP3 := by
  have hBridge1 : q11EdgeS004G019082F00LogP3 = N3.frac (1275604019541688855636869283485476652129157914599279977961035096801) (84519794754478122065334938373582288267545970718715218395728868402602402529) := rfl
  have hBridge2 : q11EdgeS004G019082F00LogP2 = N3.frac (117618937714440404847127679340689643581371201) (19259231603263561538225309401768224478594306306881) := rfl
  have hBridge3 : q11EdgeS004G019082F00LogY = N3.frac (-104140417199) (2094882838353) := rfl
  have hInt4 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104140417199 : Int) * (-104140417199 : Int) * (4388534106425921527752609 : Int) = (10845226494381775005601 : Int) * 2094882838353 * 2094882838353 := rfl
  have hBridge8 : (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) = N3.frac (10845226494381775005601) (4388534106425921527752609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F00LogY ^ 2) = (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) := pow_two q11EdgeS004G019082F00LogY
  have hBridge10 : (q11EdgeS004G019082F00LogY ^ 2) = N3.frac (10845226494381775005601) (4388534106425921527752609) := hBridge9.trans hBridge8
  have hInt11 : (19259231603263561538225309401768224478594306306881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84519794754478122065334938373582288267545970718715218395728868402602402529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117618937714440404847127679340689643581371201 : Int) * (10845226494381775005601 : Int) * (84519794754478122065334938373582288267545970718715218395728868402602402529 : Int) = (1275604019541688855636869283485476652129157914599279977961035096801 : Int) * 19259231603263561538225309401768224478594306306881 * 4388534106425921527752609 := rfl
  have hBridge15 : (q11EdgeS004G019082F00LogP2 * (q11EdgeS004G019082F00LogY ^ 2)) = N3.frac (1275604019541688855636869283485476652129157914599279977961035096801) (84519794754478122065334938373582288267545970718715218395728868402602402529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84519794754478122065334938373582288267545970718715218395728868402602402529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84519794754478122065334938373582288267545970718715218395728868402602402529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1275604019541688855636869283485476652129157914599279977961035096801 : Int) * 84519794754478122065334938373582288267545970718715218395728868402602402529 = (1275604019541688855636869283485476652129157914599279977961035096801 : Int) * 84519794754478122065334938373582288267545970718715218395728868402602402529 := rfl
  have hBridge19 : (q11EdgeS004G019082F00LogP2 * (q11EdgeS004G019082F00LogY ^ 2)) = q11EdgeS004G019082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F00LogY ^ 2) 2 q11EdgeS004G019082F00LogP2 q11EdgeS004G019082F00LogP3 q11EdgeS004G019082F00LogP2_exact hBridge19
theorem q11EdgeS004G019082F00LogP4_exact : (q11EdgeS004G019082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G019082F00LogP4 := by
  have hBridge1 : q11EdgeS004G019082F00LogP4 = N3.frac (13834214509073411446362702372785253103014337630990664601728307524746701176334959352182401) (370918001948145935021717807414406917147645872735429825212856722487495254365666728052634533347948161) := rfl
  have hBridge2 : q11EdgeS004G019082F00LogP3 = N3.frac (1275604019541688855636869283485476652129157914599279977961035096801) (84519794754478122065334938373582288267545970718715218395728868402602402529) := rfl
  have hBridge3 : q11EdgeS004G019082F00LogY = N3.frac (-104140417199) (2094882838353) := rfl
  have hInt4 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104140417199 : Int) * (-104140417199 : Int) * (4388534106425921527752609 : Int) = (10845226494381775005601 : Int) * 2094882838353 * 2094882838353 := rfl
  have hBridge8 : (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) = N3.frac (10845226494381775005601) (4388534106425921527752609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F00LogY ^ 2) = (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) := pow_two q11EdgeS004G019082F00LogY
  have hBridge10 : (q11EdgeS004G019082F00LogY ^ 2) = N3.frac (10845226494381775005601) (4388534106425921527752609) := hBridge9.trans hBridge8
  have hInt11 : (84519794754478122065334938373582288267545970718715218395728868402602402529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (370918001948145935021717807414406917147645872735429825212856722487495254365666728052634533347948161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1275604019541688855636869283485476652129157914599279977961035096801 : Int) * (10845226494381775005601 : Int) * (370918001948145935021717807414406917147645872735429825212856722487495254365666728052634533347948161 : Int) = (13834214509073411446362702372785253103014337630990664601728307524746701176334959352182401 : Int) * 84519794754478122065334938373582288267545970718715218395728868402602402529 * 4388534106425921527752609 := rfl
  have hBridge15 : (q11EdgeS004G019082F00LogP3 * (q11EdgeS004G019082F00LogY ^ 2)) = N3.frac (13834214509073411446362702372785253103014337630990664601728307524746701176334959352182401) (370918001948145935021717807414406917147645872735429825212856722487495254365666728052634533347948161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (370918001948145935021717807414406917147645872735429825212856722487495254365666728052634533347948161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (370918001948145935021717807414406917147645872735429825212856722487495254365666728052634533347948161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13834214509073411446362702372785253103014337630990664601728307524746701176334959352182401 : Int) * 370918001948145935021717807414406917147645872735429825212856722487495254365666728052634533347948161 = (13834214509073411446362702372785253103014337630990664601728307524746701176334959352182401 : Int) * 370918001948145935021717807414406917147645872735429825212856722487495254365666728052634533347948161 := rfl
  have hBridge19 : (q11EdgeS004G019082F00LogP3 * (q11EdgeS004G019082F00LogY ^ 2)) = q11EdgeS004G019082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F00LogY ^ 2) 3 q11EdgeS004G019082F00LogP3 q11EdgeS004G019082F00LogP4 q11EdgeS004G019082F00LogP3_exact hBridge19
theorem q11EdgeS004G019082F00LogP5_exact : (q11EdgeS004G019082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G019082F00LogP5 := by
  have hBridge1 : q11EdgeS004G019082F00LogP5 = N3.frac (150035189722763722530742576827022589734754391730854652584386565006666021276229289272403204441063637473348628001) (1627786302236794841368767966537149422372556283380806492594534987117292222894585933687683117829026777017934792558427764502049) := rfl
  have hBridge2 : q11EdgeS004G019082F00LogP4 = N3.frac (13834214509073411446362702372785253103014337630990664601728307524746701176334959352182401) (370918001948145935021717807414406917147645872735429825212856722487495254365666728052634533347948161) := rfl
  have hBridge3 : q11EdgeS004G019082F00LogY = N3.frac (-104140417199) (2094882838353) := rfl
  have hInt4 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104140417199 : Int) * (-104140417199 : Int) * (4388534106425921527752609 : Int) = (10845226494381775005601 : Int) * 2094882838353 * 2094882838353 := rfl
  have hBridge8 : (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) = N3.frac (10845226494381775005601) (4388534106425921527752609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F00LogY ^ 2) = (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) := pow_two q11EdgeS004G019082F00LogY
  have hBridge10 : (q11EdgeS004G019082F00LogY ^ 2) = N3.frac (10845226494381775005601) (4388534106425921527752609) := hBridge9.trans hBridge8
  have hInt11 : (370918001948145935021717807414406917147645872735429825212856722487495254365666728052634533347948161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1627786302236794841368767966537149422372556283380806492594534987117292222894585933687683117829026777017934792558427764502049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13834214509073411446362702372785253103014337630990664601728307524746701176334959352182401 : Int) * (10845226494381775005601 : Int) * (1627786302236794841368767966537149422372556283380806492594534987117292222894585933687683117829026777017934792558427764502049 : Int) = (150035189722763722530742576827022589734754391730854652584386565006666021276229289272403204441063637473348628001 : Int) * 370918001948145935021717807414406917147645872735429825212856722487495254365666728052634533347948161 * 4388534106425921527752609 := rfl
  have hBridge15 : (q11EdgeS004G019082F00LogP4 * (q11EdgeS004G019082F00LogY ^ 2)) = N3.frac (150035189722763722530742576827022589734754391730854652584386565006666021276229289272403204441063637473348628001) (1627786302236794841368767966537149422372556283380806492594534987117292222894585933687683117829026777017934792558427764502049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1627786302236794841368767966537149422372556283380806492594534987117292222894585933687683117829026777017934792558427764502049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1627786302236794841368767966537149422372556283380806492594534987117292222894585933687683117829026777017934792558427764502049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150035189722763722530742576827022589734754391730854652584386565006666021276229289272403204441063637473348628001 : Int) * 1627786302236794841368767966537149422372556283380806492594534987117292222894585933687683117829026777017934792558427764502049 = (150035189722763722530742576827022589734754391730854652584386565006666021276229289272403204441063637473348628001 : Int) * 1627786302236794841368767966537149422372556283380806492594534987117292222894585933687683117829026777017934792558427764502049 := rfl
  have hBridge19 : (q11EdgeS004G019082F00LogP4 * (q11EdgeS004G019082F00LogY ^ 2)) = q11EdgeS004G019082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F00LogY ^ 2) 4 q11EdgeS004G019082F00LogP4 q11EdgeS004G019082F00LogP5 q11EdgeS004G019082F00LogP4_exact hBridge19
theorem q11EdgeS004G019082F00LogP6_exact : (q11EdgeS004G019082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G019082F00LogP6 := by
  have hBridge1 : q11EdgeS004G019082F00LogP6 = N3.frac (1627165614670913323889229341504629702490676483786458778478761128622868710535098651310926037934853805256189177565780564437307440433601) (7143595705339107478175163739910187307284057362752914903270738255870831469694447226536096298202550847335077324244248549112182819851708866122945595841) := rfl
  have hBridge2 : q11EdgeS004G019082F00LogP5 = N3.frac (150035189722763722530742576827022589734754391730854652584386565006666021276229289272403204441063637473348628001) (1627786302236794841368767966537149422372556283380806492594534987117292222894585933687683117829026777017934792558427764502049) := rfl
  have hBridge3 : q11EdgeS004G019082F00LogY = N3.frac (-104140417199) (2094882838353) := rfl
  have hInt4 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104140417199 : Int) * (-104140417199 : Int) * (4388534106425921527752609 : Int) = (10845226494381775005601 : Int) * 2094882838353 * 2094882838353 := rfl
  have hBridge8 : (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) = N3.frac (10845226494381775005601) (4388534106425921527752609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F00LogY ^ 2) = (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) := pow_two q11EdgeS004G019082F00LogY
  have hBridge10 : (q11EdgeS004G019082F00LogY ^ 2) = N3.frac (10845226494381775005601) (4388534106425921527752609) := hBridge9.trans hBridge8
  have hInt11 : (1627786302236794841368767966537149422372556283380806492594534987117292222894585933687683117829026777017934792558427764502049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7143595705339107478175163739910187307284057362752914903270738255870831469694447226536096298202550847335077324244248549112182819851708866122945595841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (150035189722763722530742576827022589734754391730854652584386565006666021276229289272403204441063637473348628001 : Int) * (10845226494381775005601 : Int) * (7143595705339107478175163739910187307284057362752914903270738255870831469694447226536096298202550847335077324244248549112182819851708866122945595841 : Int) = (1627165614670913323889229341504629702490676483786458778478761128622868710535098651310926037934853805256189177565780564437307440433601 : Int) * 1627786302236794841368767966537149422372556283380806492594534987117292222894585933687683117829026777017934792558427764502049 * 4388534106425921527752609 := rfl
  have hBridge15 : (q11EdgeS004G019082F00LogP5 * (q11EdgeS004G019082F00LogY ^ 2)) = N3.frac (1627165614670913323889229341504629702490676483786458778478761128622868710535098651310926037934853805256189177565780564437307440433601) (7143595705339107478175163739910187307284057362752914903270738255870831469694447226536096298202550847335077324244248549112182819851708866122945595841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7143595705339107478175163739910187307284057362752914903270738255870831469694447226536096298202550847335077324244248549112182819851708866122945595841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7143595705339107478175163739910187307284057362752914903270738255870831469694447226536096298202550847335077324244248549112182819851708866122945595841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1627165614670913323889229341504629702490676483786458778478761128622868710535098651310926037934853805256189177565780564437307440433601 : Int) * 7143595705339107478175163739910187307284057362752914903270738255870831469694447226536096298202550847335077324244248549112182819851708866122945595841 = (1627165614670913323889229341504629702490676483786458778478761128622868710535098651310926037934853805256189177565780564437307440433601 : Int) * 7143595705339107478175163739910187307284057362752914903270738255870831469694447226536096298202550847335077324244248549112182819851708866122945595841 := rfl
  have hBridge19 : (q11EdgeS004G019082F00LogP5 * (q11EdgeS004G019082F00LogY ^ 2)) = q11EdgeS004G019082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F00LogY ^ 2) 5 q11EdgeS004G019082F00LogP5 q11EdgeS004G019082F00LogP6 q11EdgeS004G019082F00LogP5_exact hBridge19
def q11EdgeS004G019082F00LogPositive : QI := ⟨((1088481272023 : Rat) / 549755813888), ((136060159003 : Rat) / 68719476736)⟩
theorem q11EdgeS004G019082F00LogPositive_exact : logPos q11EdgeS004G019082F00LogArgument q11EdgeS004G019082F00LogK = q11EdgeS004G019082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G019082F00LogArgument q11EdgeS004G019082F00LogK q11EdgeS004G019082F00LogDown q11EdgeS004G019082F00LogUp q11EdgeS004G019082F00LogY q11EdgeS004G019082F00LogH0 q11EdgeS004G019082F00LogP6 q11EdgeS004G019082F00LogPositive
    q11EdgeS004G019082F00LogDown_exact q11EdgeS004G019082F00LogUp_exact q11EdgeS004G019082F00LogY_exact q11EdgeS004G019082F00LogH0_exact q11EdgeS004G019082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F00LogDown = N3.frac (995371210577) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G019082F00LogUp = N3.frac (497685605289) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G019082F00LogY = N3.frac (-104140417199) (2094882838353) := rfl
  have hBridge7 : q11EdgeS004G019082F00LogH0 = N3.frac (89602105480772478268101172280849081843140832568505580883634051448688402392957575412200065645452497638766173233398686234760724) (89528246623023716275282238159543218230490595585944357092699424291451072259202226352822571480596472735986413590713527047612695) := rfl
  have hBridge8 : q11EdgeS004G019082F00LogP6 = N3.frac (1627165614670913323889229341504629702490676483786458778478761128622868710535098651310926037934853805256189177565780564437307440433601) (7143595705339107478175163739910187307284057362752914903270738255870831469694447226536096298202550847335077324244248549112182819851708866122945595841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (995371210577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 995371210576 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G019082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2094882838353 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2094882838352 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-104140417199 : Int) * 1 < (0 : Int) * 2094882838353 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104140417198 rfl
  have hBridge16 : q11EdgeS004G019082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G019082F00LogY) = N3.frac (104140417199) (2094882838353) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-104140417199) (2094882838353))
  have hInt18 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (89528246623023716275282238159543218230490595585944357092699424291451072259202226352822571480596472735986413590713527047612695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (187551187398407309949997416171830423860662233048756567938277957094364058167382860065417723756276168470603397708158927984014518674235691335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-104140417199 : Int) * (89602105480772478268101172280849081843140832568505580883634051448688402392957575412200065645452497638766173233398686234760724 : Int) * (187551187398407309949997416171830423860662233048756567938277957094364058167382860065417723756276168470603397708158927984014518674235691335 : Int) = (-9331200646676450359637217054868597781100782180196377941181489189109040566555391842934019230772610321237671676134845985186480253299292076 : Int) * 2094882838353 * 89528246623023716275282238159543218230490595585944357092699424291451072259202226352822571480596472735986413590713527047612695 := rfl
  have hBridge22 : (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogH0) = N3.frac (-9331200646676450359637217054868597781100782180196377941181489189109040566555391842934019230772610321237671676134845985186480253299292076) (187551187398407309949997416171830423860662233048756567938277957094364058167382860065417723756276168470603397708158927984014518674235691335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (187551187398407309949997416171830423860662233048756567938277957094364058167382860065417723756276168470603397708158927984014518674235691335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187551187398407309949997416171830423860662233048756567938277957094364058167382860065417723756276168470603397708158927984014518674235691335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9331200646676450359637217054868597781100782180196377941181489189109040566555391842934019230772610321237671676134845985186480253299292076 : Int) * (187551187398407309949997416171830423860662233048756567938277957094364058167382860065417723756276168470603397708158927984014518674235691335 : Int) = (-18662401293352900719274434109737195562201564360392755882362978378218081133110783685868038461545220642475343352269691970372960506598584152 : Int) * 1 * 187551187398407309949997416171830423860662233048756567938277957094364058167382860065417723756276168470603397708158927984014518674235691335 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogH0)) = N3.frac (-18662401293352900719274434109737195562201564360392755882362978378218081133110783685868038461545220642475343352269691970372960506598584152) (187551187398407309949997416171830423860662233048756567938277957094364058167382860065417723756276168470603397708158927984014518674235691335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7143595705339107478175163739910187307284057362752914903270738255870831469694447226536096298202550847335077324244248549112182819851708866122945595841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14964996047247090510251315016373579851583100279709894114388078600668428194975618107569306193587096011170111971071519901199731663862391144021051556476394872089873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104140417199 : Int) * (1627165614670913323889229341504629702490676483786458778478761128622868710535098651310926037934853805256189177565780564437307440433601 : Int) * (14964996047247090510251315016373579851583100279709894114388078600668428194975618107569306193587096011170111971071519901199731663862391144021051556476394872089873 : Int) = (169453705963696188640192156886884183607386298429260176417594106495449647847328340080142065857567775662452240028569079246586899526982049597903599 : Int) * 2094882838353 * 7143595705339107478175163739910187307284057362752914903270738255870831469694447226536096298202550847335077324244248549112182819851708866122945595841 := rfl
  have hBridge32 : ((-q11EdgeS004G019082F00LogY) * q11EdgeS004G019082F00LogP6) = N3.frac (169453705963696188640192156886884183607386298429260176417594106495449647847328340080142065857567775662452240028569079246586899526982049597903599) (14964996047247090510251315016373579851583100279709894114388078600668428194975618107569306193587096011170111971071519901199731663862391144021051556476394872089873) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2094882838353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-104140417199 : Int) * (-104140417199 : Int) * (4388534106425921527752609 : Int) = (10845226494381775005601 : Int) * 2094882838353 * 2094882838353 := rfl
  have hBridge37 : (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) = N3.frac (10845226494381775005601) (4388534106425921527752609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G019082F00LogY ^ 2) = (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogY) := pow_two q11EdgeS004G019082F00LogY
  have hBridge39 : (q11EdgeS004G019082F00LogY ^ 2) = N3.frac (10845226494381775005601) (4388534106425921527752609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4388534106425921527752609 - (10845226494381775005601 : Int) * 1) * (4388534106425921527752609 : Int) = (4377688879931539752747008 : Int) * 1 * 4388534106425921527752609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G019082F00LogY ^ 2)) = N3.frac (4377688879931539752747008) (4388534106425921527752609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14964996047247090510251315016373579851583100279709894114388078600668428194975618107569306193587096011170111971071519901199731663862391144021051556476394872089873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4388534106425921527752609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14928013590762981996671451690110435870202775917850014047980324395885760668688158955630845310822446452046627381363016055427027040740555253596104831391961895141376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4377688879931539752747008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (169453705963696188640192156886884183607386298429260176417594106495449647847328340080142065857567775662452240028569079246586899526982049597903599 : Int) * 4388534106425921527752609 * (14928013590762981996671451690110435870202775917850014047980324395885760668688158955630845310822446452046627381363016055427027040740555253596104831391961895141376 : Int) = (169453705963696188640192156886884183607386298429260176417594106495449647847328340080142065857567775662452240028569079246586899526982049597903599 : Int) * 14964996047247090510251315016373579851583100279709894114388078600668428194975618107569306193587096011170111971071519901199731663862391144021051556476394872089873 * (4377688879931539752747008 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G019082F00LogY) * q11EdgeS004G019082F00LogP6) / ((1 : Rat) - (q11EdgeS004G019082F00LogY ^ 2))) = N3.frac (169453705963696188640192156886884183607386298429260176417594106495449647847328340080142065857567775662452240028569079246586899526982049597903599) (14928013590762981996671451690110435870202775917850014047980324395885760668688158955630845310822446452046627381363016055427027040740555253596104831391961895141376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14928013590762981996671451690110435870202775917850014047980324395885760668688158955630845310822446452046627381363016055427027040740555253596104831391961895141376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7464006795381490998335725845055217935101387958925007023990162197942880334344079477815422655411223226023313690681508027713513520370277626798052415695980947570688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (169453705963696188640192156886884183607386298429260176417594106495449647847328340080142065857567775662452240028569079246586899526982049597903599 : Int) * (7464006795381490998335725845055217935101387958925007023990162197942880334344079477815422655411223226023313690681508027713513520370277626798052415695980947570688 : Int) = (169453705963696188640192156886884183607386298429260176417594106495449647847328340080142065857567775662452240028569079246586899526982049597903599 : Int) * 1 * 14928013590762981996671451690110435870202775917850014047980324395885760668688158955630845310822446452046627381363016055427027040740555253596104831391961895141376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G019082F00LogY) * q11EdgeS004G019082F00LogP6) / ((1 : Rat) - (q11EdgeS004G019082F00LogY ^ 2)))) = N3.frac (169453705963696188640192156886884183607386298429260176417594106495449647847328340080142065857567775662452240028569079246586899526982049597903599) (7464006795381490998335725845055217935101387958925007023990162197942880334344079477815422655411223226023313690681508027713513520370277626798052415695980947570688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G019082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G019082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G019082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G019082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((497685605289 : Int) * 1099511627776 - (995371210577 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G019082F00LogUp - q11EdgeS004G019082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (995371210577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (995371210577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (995371210577 : Int) = (1 : Int) * 1099511627776 * (995371210577 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G019082F00LogUp - q11EdgeS004G019082F00LogDown) / q11EdgeS004G019082F00LogDown) = N3.frac (1) (995371210577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (187551187398407309949997416171830423860662233048756567938277957094364058167382860065417723756276168470603397708158927984014518674235691335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7464006795381490998335725845055217935101387958925007023990162197942880334344079477815422655411223226023313690681508027713513520370277626798052415695980947570688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (410520373745982004908464921478036986430576337740875386319458920886858418388924371279848246047617277431282252987482941524243243620365269473892882863278952116387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18662401293352900719274434109737195562201564360392755882362978378218081133110783685868038461545220642475343352269691970372960506598584152 : Int) * 7464006795381490998335725845055217935101387958925007023990162197942880334344079477815422655411223226023313690681508027713513520370277626798052415695980947570688 - (169453705963696188640192156886884183607386298429260176417594106495449647847328340080142065857567775662452240028569079246586899526982049597903599 : Int) * 187551187398407309949997416171830423860662233048756567938277957094364058167382860065417723756276168470603397708158927984014518674235691335) * (410520373745982004908464921478036986430576337740875386319458920886858418388924371279848246047617277431282252987482941524243243620365269473892882863278952116387840 : Int) = (-40849093307365498713770925303827014338731941514394810565848221266621688693544674084535117707555084565299999003275833505693044308365721060570998751321930611806553 : Int) * 187551187398407309949997416171830423860662233048756567938277957094364058167382860065417723756276168470603397708158927984014518674235691335 * 7464006795381490998335725845055217935101387958925007023990162197942880334344079477815422655411223226023313690681508027713513520370277626798052415695980947570688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F00LogY) * q11EdgeS004G019082F00LogP6) / ((1 : Rat) - (q11EdgeS004G019082F00LogY ^ 2))))) = N3.frac (-40849093307365498713770925303827014338731941514394810565848221266621688693544674084535117707555084565299999003275833505693044308365721060570998751321930611806553) (410520373745982004908464921478036986430576337740875386319458920886858418388924371279848246047617277431282252987482941524243243620365269473892882863278952116387840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G019082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (410520373745982004908464921478036986430576337740875386319458920886858418388924371279848246047617277431282252987482941524243243620365269473892882863278952116387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (39150273680303764811369411609462450640733369611823595649667636955915300215618550422653984646569946044090485857723516609596561777149702975644386564567465984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-40849093307365498713770925303827014338731941514394810565848221266621688693544674084535117707555084565299999003275833505693044308365721060570998751321930611806553 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 410520373745982004908464921478036986430576337740875386319458920886858418388924371279848246047617277431282252987482941524243243620365269473892882863278952116387840) * (39150273680303764811369411609462450640733369611823595649667636955915300215618550422653984646569946044090485857723516609596561777149702975644386564567465984000000000000000000000 : Int) = (77515032345386673305788427481402826553340426381585036963295160105929551066887199676011732977516321510012266588616248269426374292332354757696841590813929397760376500783591098359 : Int) * 410520373745982004908464921478036986430576337740875386319458920886858418388924371279848246047617277431282252987482941524243243620365269473892882863278952116387840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F00LogY) * q11EdgeS004G019082F00LogP6) / ((1 : Rat) - (q11EdgeS004G019082F00LogY ^ 2))))) + ((q11EdgeS004G019082F00LogK : Rat) * L2.lo)) = N3.frac (77515032345386673305788427481402826553340426381585036963295160105929551066887199676011732977516321510012266588616248269426374292332354757696841590813929397760376500783591098359) (39150273680303764811369411609462450640733369611823595649667636955915300215618550422653984646569946044090485857723516609596561777149702975644386564567465984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (187551187398407309949997416171830423860662233048756567938277957094364058167382860065417723756276168470603397708158927984014518674235691335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7464006795381490998335725845055217935101387958925007023990162197942880334344079477815422655411223226023313690681508027713513520370277626798052415695980947570688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (136840124581994001636154973826012328810192112580291795439819640295619472796308123759949415349205759143760750995827647174747747873455089824630960954426317372129280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18662401293352900719274434109737195562201564360392755882362978378218081133110783685868038461545220642475343352269691970372960506598584152 : Int) * 7464006795381490998335725845055217935101387958925007023990162197942880334344079477815422655411223226023313690681508027713513520370277626798052415695980947570688 + (169453705963696188640192156886884183607386298429260176417594106495449647847328340080142065857567775662452240028569079246586899526982049597903599 : Int) * 187551187398407309949997416171830423860662233048756567938277957094364058167382860065417723756276168470603397708158927984014518674235691335) * (136840124581994001636154973826012328810192112580291795439819640295619472796308123759949415349205759143760750995827647174747747873455089824630960954426317372129280 : Int) = (-13616364435788493357954423099082087972531561319044871251118464682667427586064319861691284833812558583224251556940170211982213721922334645337350261098824947470221 : Int) * 187551187398407309949997416171830423860662233048756567938277957094364058167382860065417723756276168470603397708158927984014518674235691335 * 7464006795381490998335725845055217935101387958925007023990162197942880334344079477815422655411223226023313690681508027713513520370277626798052415695980947570688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F00LogY) * q11EdgeS004G019082F00LogP6) / ((1 : Rat) - (q11EdgeS004G019082F00LogY ^ 2))))) = N3.frac (-13616364435788493357954423099082087972531561319044871251118464682667427586064319861691284833812558583224251556940170211982213721922334645337350261098824947470221) (136840124581994001636154973826012328810192112580291795439819640295619472796308123759949415349205759143760750995827647174747747873455089824630960954426317372129280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (136840124581994001636154973826012328810192112580291795439819640295619472796308123759949415349205759143760750995827647174747747873455089824630960954426317372129280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (995371210577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (136840124581994001636154973826012328810192112580291795439819640295619472796308123759949415349205759143760750995827647174747747873455089824630960954426317372129280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13616364435788493357954423099082087972531561319044871251118464682667427586064319861691284833812558583224251556940170211982213721922334645337350261098824947470221 : Int) * 995371210577 + (1 : Int) * 136840124581994001636154973826012328810192112580291795439819640295619472796308123759949415349205759143760750995827647174747747873455089824630960954426317372129280) * (136840124581994001636154973826012328810192112580291795439819640295619472796308123759949415349205759143760750995827647174747747873455089824630960954426317372129280 : Int) = (-13616364435651016883722593472420101959050172401807220076403287751209702833462210453137172649852338671695808946879297178502870968119794004314199571463876581789581 : Int) * 136840124581994001636154973826012328810192112580291795439819640295619472796308123759949415349205759143760750995827647174747747873455089824630960954426317372129280 * 995371210577 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F00LogY) * q11EdgeS004G019082F00LogP6) / ((1 : Rat) - (q11EdgeS004G019082F00LogY ^ 2))))) + ((q11EdgeS004G019082F00LogUp - q11EdgeS004G019082F00LogDown) / q11EdgeS004G019082F00LogDown)) = N3.frac (-13616364435651016883722593472420101959050172401807220076403287751209702833462210453137172649852338671695808946879297178502870968119794004314199571463876581789581) (136840124581994001636154973826012328810192112580291795439819640295619472796308123759949415349205759143760750995827647174747747873455089824630960954426317372129280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G019082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (136840124581994001636154973826012328810192112580291795439819640295619472796308123759949415349205759143760750995827647174747747873455089824630960954426317372129280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (13050091226767921603789803869820816880244456537274531883222545651971766738539516807551328215523315348030161952574505536532187259049900991881462188189155328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13616364435651016883722593472420101959050172401807220076403287751209702833462210453137172649852338671695808946879297178502870968119794004314199571463876581789581 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 136840124581994001636154973826012328810192112580291795439819640295619472796308123759949415349205759143760750995827647174747747873455089824630960954426317372129280) * (13050091226767921603789803869820816880244456537274531883222545651971766738539516807551328215523315348030161952574505536532187259049900991881462188189155328000000000000000000000 : Int) = (25838344115142002472773830647633843645612771619427247952911756676310445650330846861601542288445993585614469572862927286024048381250244779468166460898223400011677238001708509187 : Int) * 136840124581994001636154973826012328810192112580291795439819640295619472796308123759949415349205759143760750995827647174747747873455089824630960954426317372129280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F00LogY) * q11EdgeS004G019082F00LogP6) / ((1 : Rat) - (q11EdgeS004G019082F00LogY ^ 2))))) + ((q11EdgeS004G019082F00LogUp - q11EdgeS004G019082F00LogDown) / q11EdgeS004G019082F00LogDown)) + ((q11EdgeS004G019082F00LogK : Rat) * L2.hi)) = N3.frac (25838344115142002472773830647633843645612771619427247952911756676310445650330846861601542288445993585614469572862927286024048381250244779468166460898223400011677238001708509187) (13050091226767921603789803869820816880244456537274531883222545651971766738539516807551328215523315348030161952574505536532187259049900991881462188189155328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (39150273680303764811369411609462450640733369611823595649667636955915300215618550422653984646569946044090485857723516609596561777149702975644386564567465984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2176962544046 : Int) * 39150273680303764811369411609462450640733369611823595649667636955915300215618550422653984646569946044090485857723516609596561777149702975644386564567465984000000000000000000000 ≤ (77515032345386673305788427481402826553340426381585036963295160105929551066887199676011732977516321510012266588616248269426374292332354757696841590813929397760376500783591098359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14153084754553300699049838270108835760935435606112350910638177245250497538453378407695965253171741522738569610268107869767154774292210449988050734044203907185188067487812419584 rfl
  have hInt115 : (77515032345386673305788427481402826553340426381585036963295160105929551066887199676011732977516321510012266588616248269426374292332354757696841590813929397760376500783591098359 : Int) * 1099511627776 < ((2176962544046 : Int)+1) * 39150273680303764811369411609462450640733369611823595649667636955915300215618550422653984646569946044090485857723516609596561777149702975644386564567465984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24997188925750464112319573339353614879797934005711244739029459710664802677165172014958019393398204521351916247455408739829407002857492525656335830523262076814811932512187580415 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F00LogY) * q11EdgeS004G019082F00LogP6) / ((1 : Rat) - (q11EdgeS004G019082F00LogY ^ 2))))) + ((q11EdgeS004G019082F00LogK : Rat) * L2.lo))) = N3.frac (2176962544046) 1099511627776 := root129_rdn_cert (2176962544046 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13050091226767921603789803869820816880244456537274531883222545651971766738539516807551328215523315348030161952574505536532187259049900991881462188189155328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2176962544048 : Int)-1) * 13050091226767921603789803869820816880244456537274531883222545651971766738539516807551328215523315348030161952574505536532187259049900991881462188189155328000000000000000000000 < (25838344115142002472773830647633843645612771619427247952911756676310445650330846861601542288445993585614469572862927286024048381250244779468166460898223400011677238001708509187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6083708390867868190552587958478765597303769352802482873678053959005955135037579281825227293037682871320082658430297187162188061753230737835606714407684947186288405268620378111 rfl
  have hInt119 : (25838344115142002472773830647633843645612771619427247952911756676310445650330846861601542288445993585614469572862927286024048381250244779468166460898223400011677238001708509187 : Int) * 1099511627776 ≤ (2176962544048 : Int) * 13050091226767921603789803869820816880244456537274531883222545651971766738539516807551328215523315348030161952574505536532187259049900991881462188189155328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6966382835900053413237215911342051282940687184472049009544491692965811603501937525726100922485632476710079294144208349369999197296670254045855473781470380813711594731379621888 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F00LogY) * q11EdgeS004G019082F00LogP6) / ((1 : Rat) - (q11EdgeS004G019082F00LogY ^ 2))))) + ((q11EdgeS004G019082F00LogUp - q11EdgeS004G019082F00LogDown) / q11EdgeS004G019082F00LogDown)) + ((q11EdgeS004G019082F00LogK : Rat) * L2.hi))) = N3.frac (2176962544048) 1099511627776 := root129_rup_cert (2176962544048 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G019082F00LogPositive.lo = N3.frac (1088481272023) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G019082F00LogPositive.hi = N3.frac (136060159003) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2176962544046 : Int) * 549755813888 = (1088481272023 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G019082F00LogY) * q11EdgeS004G019082F00LogP6) / ((1 : Rat) - (q11EdgeS004G019082F00LogY ^ 2))))) + ((q11EdgeS004G019082F00LogK : Rat) * L2.lo))) = q11EdgeS004G019082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2176962544048 : Int) * 68719476736 = (136060159003 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G019082F00LogY * q11EdgeS004G019082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G019082F00LogY) * q11EdgeS004G019082F00LogP6) / ((1 : Rat) - (q11EdgeS004G019082F00LogY ^ 2))))) + ((q11EdgeS004G019082F00LogUp - q11EdgeS004G019082F00LogDown) / q11EdgeS004G019082F00LogDown)) + ((q11EdgeS004G019082F00LogK : Rat) * L2.hi))) = q11EdgeS004G019082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G019082F00LogValue : QI := ⟨((1088481272023 : Rat) / 549755813888), ((136060159003 : Rat) / 68719476736)⟩
theorem q11EdgeS004G019082F00LogValue_exact : logI q11EdgeS004G019082F00LogArgument = q11EdgeS004G019082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G019082F00LogArgument q11EdgeS004G019082F00LogK q11EdgeS004G019082F00LogPositive q11EdgeS004G019082F00LogValue q11EdgeS004G019082F00LogK_exact q11EdgeS004G019082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F00LogArgument = N3.frac (380518339558059959414814031902970239601801) (52541244723610238664621815283570025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (52541244723610238664621815283570025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52541244723610238664621815283570024999999 rfl
  have hInt7 : (0 : Int) * 52541244723610238664621815283570025000000 < (380518339558059959414814031902970239601801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380518339558059959414814031902970239601800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G019082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082F00LogPositive.lo = N3.frac (1088481272023) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G019082F00LogPositive.hi = N3.frac (136060159003) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G019082F00LogValue.lo = N3.frac (1088481272023) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G019082F00LogValue.hi = N3.frac (136060159003) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1088481272023 : Int) * 549755813888 = (1088481272023 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G019082F00LogPositive.lo = q11EdgeS004G019082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (136060159003 : Int) * 68719476736 = (136060159003 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G019082F00LogPositive.hi = q11EdgeS004G019082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G019082F00AtanMagnitude : Rat := ((591500725901121260349 : Rat) / 175057792790000000000)
def q11EdgeS004G019082F00AtanReduced : Rat := ((175057792790000000000 : Rat) / 591500725901121260349)
def q11EdgeS004G019082F00AtanRatio : Rat := ((108730445258878739651 : Rat) / 2541060696394485041396)
def q11EdgeS004G019082F00AtanDown : Rat := ((23523717679 : Rat) / 549755813888)
def q11EdgeS004G019082F00AtanUp : Rat := ((47047435359 : Rat) / 1099511627776)
def q11EdgeS004G019082F00AtanIndex : Nat := 1
theorem q11EdgeS004G019082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G019082F00AtanArgument = q11EdgeS004G019082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G019082F00AtanArgument = N3.frac (591500725901121260349) (175057792790000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (0 : Int) * 175057792790000000000 ≤ (591500725901121260349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 591500725901121260349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G019082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G019082F00AtanMagnitude = N3.frac (591500725901121260349) (175057792790000000000) := rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (591500725901121260349 : Int) * 175057792790000000000 = (591500725901121260349 : Int) * 175057792790000000000 := rfl
  have hBridge11 : q11EdgeS004G019082F00AtanArgument = q11EdgeS004G019082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G019082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G019082F00AtanMagnitude = q11EdgeS004G019082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G019082F00AtanMagnitude = N3.frac (591500725901121260349) (175057792790000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt5 : (1 : Int) * 175057792790000000000 < (591500725901121260349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416442933111121260348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G019082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (175057792790000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (591500725901121260349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (591500725901121260349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 175057792790000000000 * (591500725901121260349 : Int) = (175057792790000000000 : Int) * 1 * (591500725901121260349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G019082F00AtanMagnitude) = N3.frac (175057792790000000000) (591500725901121260349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G019082F00AtanReduced = N3.frac (175057792790000000000) (591500725901121260349) := rfl
  have hInt14 : (591500725901121260349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (591500725901121260349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (175057792790000000000 : Int) * 591500725901121260349 = (175057792790000000000 : Int) * 591500725901121260349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G019082F00AtanMagnitude) = q11EdgeS004G019082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G019082F00AtanIndex_exact : atIdx q11EdgeS004G019082F00AtanReduced = q11EdgeS004G019082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G019082F00AtanReduced = N3.frac (175057792790000000000) (591500725901121260349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (591500725901121260349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 591500725901121260348 rfl
  have hInt12 : (1 : Int) * 591500725901121260349 ≤ (175057792790000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 808961616418878739651 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G019082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (591500725901121260349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 591500725901121260348 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (175057792790000000000 : Int) * 8 < (3 : Int) * 591500725901121260349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374039835383363781046 rfl
  have hBridge25 : q11EdgeS004G019082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G019082F00AtanIndex]
theorem q11EdgeS004G019082F00AtanRatio_exact : (q11EdgeS004G019082F00AtanReduced - (q11EdgeS004G019082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G019082F00AtanReduced * ((q11EdgeS004G019082F00AtanIndex : Rat) / 4)) = q11EdgeS004G019082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G019082F00AtanReduced = N3.frac (175057792790000000000) (591500725901121260349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G019082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G019082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G019082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G019082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (591500725901121260349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2366002903604485041396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((175057792790000000000 : Int) * 4 - (1 : Int) * 591500725901121260349) * (2366002903604485041396 : Int) = (108730445258878739651 : Int) * 591500725901121260349 * 4 := rfl
  have hBridge16 : (q11EdgeS004G019082F00AtanReduced - ((q11EdgeS004G019082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (108730445258878739651) (2366002903604485041396) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (591500725901121260349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (591500725901121260349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175057792790000000000 : Int) * (1 : Int) * (591500725901121260349 : Int) = (43764448197500000000 : Int) * 591500725901121260349 * 4 := rfl
  have hBridge22 : (q11EdgeS004G019082F00AtanReduced * ((q11EdgeS004G019082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (43764448197500000000) (591500725901121260349) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (591500725901121260349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (591500725901121260349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 591500725901121260349 + (43764448197500000000 : Int) * 1) * (591500725901121260349 : Int) = (635265174098621260349 : Int) * 1 * 591500725901121260349 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G019082F00AtanReduced * ((q11EdgeS004G019082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (635265174098621260349) (591500725901121260349) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2366002903604485041396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (591500725901121260349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2541060696394485041396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (635265174098621260349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (108730445258878739651 : Int) * 591500725901121260349 * (2541060696394485041396 : Int) = (108730445258878739651 : Int) * 2366002903604485041396 * (635265174098621260349 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082F00AtanReduced - ((q11EdgeS004G019082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082F00AtanReduced * ((q11EdgeS004G019082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (108730445258878739651) (2541060696394485041396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G019082F00AtanRatio = N3.frac (108730445258878739651) (2541060696394485041396) := rfl
  have hInt35 : (2541060696394485041396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2541060696394485041396 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (108730445258878739651 : Int) * 2541060696394485041396 = (108730445258878739651 : Int) * 2541060696394485041396 := rfl
  have hBridge38 : ((q11EdgeS004G019082F00AtanReduced - ((q11EdgeS004G019082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G019082F00AtanReduced * ((q11EdgeS004G019082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G019082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G019082F00AtanDown_exact : rdn q11EdgeS004G019082F00AtanRatio = q11EdgeS004G019082F00AtanDown := by
  have hBridge1 : q11EdgeS004G019082F00AtanRatio = N3.frac (108730445258878739651) (2541060696394485041396) := rfl
  have hInt2 : 0 < (2541060696394485041396 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47047435358 : Int) * 2541060696394485041396 ≤ (108730445258878739651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1025026097494060066408 rfl
  have hInt4 : (108730445258878739651 : Int) * 1099511627776 < ((47047435358 : Int)+1) * 2541060696394485041396 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1516034598900424974987 rfl
  have hBridge5 : (rdn q11EdgeS004G019082F00AtanRatio) = N3.frac (47047435358) 1099511627776 := root129_rdn_cert (47047435358 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082F00AtanDown = N3.frac (23523717679) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47047435358 : Int) * 549755813888 = (23523717679 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G019082F00AtanRatio) = q11EdgeS004G019082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G019082F00AtanUp_exact : rup q11EdgeS004G019082F00AtanRatio = q11EdgeS004G019082F00AtanUp := by
  have hBridge1 : q11EdgeS004G019082F00AtanRatio = N3.frac (108730445258878739651) (2541060696394485041396) := rfl
  have hInt2 : 0 < (2541060696394485041396 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47047435359 : Int)-1) * 2541060696394485041396 < (108730445258878739651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025026097494060066407 rfl
  have hInt4 : (108730445258878739651 : Int) * 1099511627776 ≤ (47047435359 : Int) * 2541060696394485041396 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1516034598900424974988 rfl
  have hBridge5 : (rup q11EdgeS004G019082F00AtanRatio) = N3.frac (47047435359) 1099511627776 := root129_rup_cert (47047435359 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G019082F00AtanUp = N3.frac (47047435359) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47047435359 : Int) * 1099511627776 = (47047435359 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G019082F00AtanRatio) = q11EdgeS004G019082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G019082F00AtanH0 : Rat := ((113408597124189984767123643220427847645750915738499713683306277685190790810244594639038362430671493993788338557578053241 : Rat) / (45 * 2 ^ 390))
def q11EdgeS004G019082F00AtanH1 : Rat := ((125018179213753469762156574699753993491223747472267288280233956506974410751186082339706634896679 : Rat) / (45 * 2 ^ 312))
def q11EdgeS004G019082F00AtanH2 : Rat := ((248138388628309971011688093971822977057142693896103617765064658605060921 : Rat) / (45 * 2 ^ 234))
def q11EdgeS004G019082F00AtanH3 : Rat := ((820925713980734413056277157032055049323985157469 : Rat) / (63 * 2 ^ 156))
def q11EdgeS004G019082F00AtanH4 : Rat := ((301778701481750777828965 : Rat) / (9 * 2 ^ 78))
def q11EdgeS004G019082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G019082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G019082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G019082F00AtanP1 : Rat := ((553365293441297147041 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G019082F00AtanP2 : Rat := ((306213147985372899339557268012525975055681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G019082F00AtanP3 : Rat := ((169447728490509222749682211381096059346761528923511756419389921 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G019082F00AtanP4 : Rat := ((93766491999111882921519856002521288713431673443180542516481276530111542631050373761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G019082F00AtanP5 : Rat := ((51887122360049588239899357761181326225191494622469990668693557545704987165545196666601253774886025191201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G019082F00AtanP6 : Rat := ((28712532690593330956558424483582299877709175683932751250883576653223759894039526057357042571619557912345156958710457836386241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G019082F00AtanH6_exact : hsum (-q11EdgeS004G019082F00AtanDown ^ 2) 6 0 = q11EdgeS004G019082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G019082F00AtanDown = N3.frac (23523717679) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23523717679 : Int) * (23523717679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (553365293441297147041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F00AtanDown ^ 2) = (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) := pow_two q11EdgeS004G019082F00AtanDown
  have hBridge8 : (q11EdgeS004G019082F00AtanDown ^ 2) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F00AtanDown ^ 2)) = N3.frac (-553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G019082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G019082F00AtanH5_exact : hsum (-q11EdgeS004G019082F00AtanDown ^ 2) 5 1 = q11EdgeS004G019082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G019082F00AtanDown = N3.frac (23523717679) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23523717679 : Int) * (23523717679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (553365293441297147041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F00AtanDown ^ 2) = (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) := pow_two q11EdgeS004G019082F00AtanDown
  have hBridge8 : (q11EdgeS004G019082F00AtanDown ^ 2) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F00AtanDown ^ 2)) = N3.frac (-553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-553365293441297147041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F00AtanDown ^ 2)) * q11EdgeS004G019082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082F00AtanDown ^ 2)) * q11EdgeS004G019082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G019082F00AtanDown ^ 2)) * q11EdgeS004G019082F00AtanH6)) = q11EdgeS004G019082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F00AtanDown ^ 2) 5 0 q11EdgeS004G019082F00AtanH6 q11EdgeS004G019082F00AtanH5 q11EdgeS004G019082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_985d07f8ec7755cc : q11EdgeS004G019082F00AtanH4 = N3.frac (301778701481750777828965) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G019082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F00AtanH4_exact : hsum (-q11EdgeS004G019082F00AtanDown ^ 2) 4 2 = q11EdgeS004G019082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G019082F00AtanDown = N3.frac (23523717679) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23523717679 : Int) * (23523717679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (553365293441297147041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F00AtanDown ^ 2) = (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) := pow_two q11EdgeS004G019082F00AtanDown
  have hBridge8 : (q11EdgeS004G019082F00AtanDown ^ 2) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F00AtanDown ^ 2)) = N3.frac (-553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F00AtanH4 = N3.frac (301778701481750777828965) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_985d07f8ec7755cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-553365293441297147041 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-50305935767390649731 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F00AtanDown ^ 2)) * q11EdgeS004G019082F00AtanH5) = N3.frac (-50305935767390649731) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-50305935767390649731 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301778701481750777828965 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082F00AtanDown ^ 2)) * q11EdgeS004G019082F00AtanH5)) = N3.frac (301778701481750777828965) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301778701481750777828965 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301778701481750777828965 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G019082F00AtanDown ^ 2)) * q11EdgeS004G019082F00AtanH5)) = q11EdgeS004G019082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F00AtanDown ^ 2) 4 1 q11EdgeS004G019082F00AtanH5 q11EdgeS004G019082F00AtanH4 q11EdgeS004G019082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b82a5dff63a8f3be : q11EdgeS004G019082F00AtanH3 = N3.frac (820925713980734413056277157032055049323985157469) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G019082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F00AtanH3_exact : hsum (-q11EdgeS004G019082F00AtanDown ^ 2) 3 3 = q11EdgeS004G019082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G019082F00AtanDown = N3.frac (23523717679) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23523717679 : Int) * (23523717679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (553365293441297147041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F00AtanDown ^ 2) = (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) := pow_two q11EdgeS004G019082F00AtanDown
  have hBridge8 : (q11EdgeS004G019082F00AtanDown ^ 2) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F00AtanDown ^ 2)) = N3.frac (-553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F00AtanH3 = N3.frac (820925713980734413056277157032055049323985157469) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b82a5dff63a8f3be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F00AtanH4 = N3.frac (301778701481750777828965) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_985d07f8ec7755cc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-553365293441297147041 : Int) * (301778701481750777828965 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-166993859699782633327937338693449890353842565 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F00AtanDown ^ 2)) * q11EdgeS004G019082F00AtanH4) = N3.frac (-166993859699782633327937338693449890353842565) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-166993859699782633327937338693449890353842565 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (820925713980734413056277157032055049323985157469 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082F00AtanDown ^ 2)) * q11EdgeS004G019082F00AtanH4)) = N3.frac (820925713980734413056277157032055049323985157469) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (820925713980734413056277157032055049323985157469 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (820925713980734413056277157032055049323985157469 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G019082F00AtanDown ^ 2)) * q11EdgeS004G019082F00AtanH4)) = q11EdgeS004G019082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F00AtanDown ^ 2) 3 2 q11EdgeS004G019082F00AtanH4 q11EdgeS004G019082F00AtanH3 q11EdgeS004G019082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7f67ade5919992ac : q11EdgeS004G019082F00AtanH2 = N3.frac (248138388628309971011688093971822977057142693896103617765064658605060921) (((45 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G019082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F00AtanH2_exact : hsum (-q11EdgeS004G019082F00AtanDown ^ 2) 2 4 = q11EdgeS004G019082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G019082F00AtanDown = N3.frac (23523717679) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23523717679 : Int) * (23523717679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (553365293441297147041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F00AtanDown ^ 2) = (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) := pow_two q11EdgeS004G019082F00AtanDown
  have hBridge8 : (q11EdgeS004G019082F00AtanDown ^ 2) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F00AtanDown ^ 2)) = N3.frac (-553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F00AtanH2 = N3.frac (248138388628309971011688093971822977057142693896103617765064658605060921) (((45 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7f67ade5919992ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F00AtanH3 = N3.frac (820925713980734413056277157032055049323985157469) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b82a5dff63a8f3be
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-553365293441297147041 : Int) * (820925713980734413056277157032055049323985157469 : Int) * (((9 * 2 ^ 234 : Nat) : Int) : Int) = (-64895971230065067192623414029987846219445820406059644157242690342747 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F00AtanDown ^ 2)) * q11EdgeS004G019082F00AtanH3) = N3.frac (-64895971230065067192623414029987846219445820406059644157242690342747) (((9 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 234 : Nat) : Int) + (-64895971230065067192623414029987846219445820406059644157242690342747 : Int) * 5) * (((45 * 2 ^ 234 : Nat) : Int) : Int) = (248138388628309971011688093971822977057142693896103617765064658605060921 : Int) * 5 * ((9 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082F00AtanDown ^ 2)) * q11EdgeS004G019082F00AtanH3)) = N3.frac (248138388628309971011688093971822977057142693896103617765064658605060921) (((45 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (248138388628309971011688093971822977057142693896103617765064658605060921 : Int) * ((45 * 2 ^ 234 : Nat) : Int) = (248138388628309971011688093971822977057142693896103617765064658605060921 : Int) * ((45 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G019082F00AtanDown ^ 2)) * q11EdgeS004G019082F00AtanH3)) = q11EdgeS004G019082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F00AtanDown ^ 2) 2 3 q11EdgeS004G019082F00AtanH3 q11EdgeS004G019082F00AtanH2 q11EdgeS004G019082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_34dae12e2f3e5cd7 : q11EdgeS004G019082F00AtanH1 = N3.frac (125018179213753469762156574699753993491223747472267288280233956506974410751186082339706634896679) (((45 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G019082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F00AtanH1_exact : hsum (-q11EdgeS004G019082F00AtanDown ^ 2) 1 5 = q11EdgeS004G019082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G019082F00AtanDown = N3.frac (23523717679) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23523717679 : Int) * (23523717679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (553365293441297147041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F00AtanDown ^ 2) = (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) := pow_two q11EdgeS004G019082F00AtanDown
  have hBridge8 : (q11EdgeS004G019082F00AtanDown ^ 2) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F00AtanDown ^ 2)) = N3.frac (-553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F00AtanH1 = N3.frac (125018179213753469762156574699753993491223747472267288280233956506974410751186082339706634896679) (((45 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34dae12e2f3e5cd7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F00AtanH2 = N3.frac (248138388628309971011688093971822977057142693896103617765064658605060921) (((45 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7f67ade5919992ac
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-553365293441297147041 : Int) * (248138388628309971011688093971822977057142693896103617765064658605060921 : Int) * (((45 * 2 ^ 312 : Nat) : Int) : Int) = (-137311172237355378176728396118200723778470634567834958850512701358776306273324888201299884761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((45 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F00AtanDown ^ 2)) * q11EdgeS004G019082F00AtanH2) = N3.frac (-137311172237355378176728396118200723778470634567834958850512701358776306273324888201299884761) (((45 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 312 : Nat) : Int) + (-137311172237355378176728396118200723778470634567834958850512701358776306273324888201299884761 : Int) * 3) * (((45 * 2 ^ 312 : Nat) : Int) : Int) = (125018179213753469762156574699753993491223747472267288280233956506974410751186082339706634896679 : Int) * 3 * ((45 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082F00AtanDown ^ 2)) * q11EdgeS004G019082F00AtanH2)) = N3.frac (125018179213753469762156574699753993491223747472267288280233956506974410751186082339706634896679) (((45 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (125018179213753469762156574699753993491223747472267288280233956506974410751186082339706634896679 : Int) * ((45 * 2 ^ 312 : Nat) : Int) = (125018179213753469762156574699753993491223747472267288280233956506974410751186082339706634896679 : Int) * ((45 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G019082F00AtanDown ^ 2)) * q11EdgeS004G019082F00AtanH2)) = q11EdgeS004G019082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F00AtanDown ^ 2) 1 4 q11EdgeS004G019082F00AtanH2 q11EdgeS004G019082F00AtanH1 q11EdgeS004G019082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dc9899b9762ec66c : q11EdgeS004G019082F00AtanH0 = N3.frac (113408597124189984767123643220427847645750915738499713683306277685190790810244594639038362430671493993788338557578053241) (((45 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G019082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F00AtanH0_exact : hsum (-q11EdgeS004G019082F00AtanDown ^ 2) 0 6 = q11EdgeS004G019082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G019082F00AtanDown = N3.frac (23523717679) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23523717679 : Int) * (23523717679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (553365293441297147041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G019082F00AtanDown ^ 2) = (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) := pow_two q11EdgeS004G019082F00AtanDown
  have hBridge8 : (q11EdgeS004G019082F00AtanDown ^ 2) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G019082F00AtanDown ^ 2)) = N3.frac (-553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G019082F00AtanH0 = N3.frac (113408597124189984767123643220427847645750915738499713683306277685190790810244594639038362430671493993788338557578053241) (((45 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dc9899b9762ec66c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G019082F00AtanH1 = N3.frac (125018179213753469762156574699753993491223747472267288280233956506974410751186082339706634896679) (((45 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34dae12e2f3e5cd7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-553365293441297147041 : Int) * (125018179213753469762156574699753993491223747472267288280233956506974410751186082339706634896679 : Int) * (((45 * 2 ^ 390 : Nat) : Int) : Int) = (-69180721426115364239992267985760112878733360440772720384807319036887891667371921834724383397063051734750054505576839 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((45 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G019082F00AtanDown ^ 2)) * q11EdgeS004G019082F00AtanH1) = N3.frac (-69180721426115364239992267985760112878733360440772720384807319036887891667371921834724383397063051734750054505576839) (((45 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 390 : Nat) : Int) + (-69180721426115364239992267985760112878733360440772720384807319036887891667371921834724383397063051734750054505576839 : Int) * 1) * (((45 * 2 ^ 390 : Nat) : Int) : Int) = (113408597124189984767123643220427847645750915738499713683306277685190790810244594639038362430671493993788338557578053241 : Int) * 1 * ((45 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082F00AtanDown ^ 2)) * q11EdgeS004G019082F00AtanH1)) = N3.frac (113408597124189984767123643220427847645750915738499713683306277685190790810244594639038362430671493993788338557578053241) (((45 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (113408597124189984767123643220427847645750915738499713683306277685190790810244594639038362430671493993788338557578053241 : Int) * ((45 * 2 ^ 390 : Nat) : Int) = (113408597124189984767123643220427847645750915738499713683306277685190790810244594639038362430671493993788338557578053241 : Int) * ((45 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G019082F00AtanDown ^ 2)) * q11EdgeS004G019082F00AtanH1)) = q11EdgeS004G019082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G019082F00AtanDown ^ 2) 0 5 q11EdgeS004G019082F00AtanH1 q11EdgeS004G019082F00AtanH0 q11EdgeS004G019082F00AtanH1_exact hBridge33
theorem q11EdgeS004G019082F00AtanP0_exact : (q11EdgeS004G019082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G019082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G019082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G019082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_79c0afe91a947ed5 : q11EdgeS004G019082F00AtanP1 = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G019082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F00AtanP1_exact : (q11EdgeS004G019082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G019082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G019082F00AtanP1 = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_79c0afe91a947ed5
  have hBridge2 : q11EdgeS004G019082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G019082F00AtanDown = N3.frac (23523717679) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23523717679 : Int) * (23523717679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (553365293441297147041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F00AtanDown ^ 2) = (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) := pow_two q11EdgeS004G019082F00AtanDown
  have hBridge10 : (q11EdgeS004G019082F00AtanDown ^ 2) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (553365293441297147041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (553365293441297147041 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F00AtanP0 * (q11EdgeS004G019082F00AtanDown ^ 2)) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (553365293441297147041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (553365293441297147041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F00AtanP0 * (q11EdgeS004G019082F00AtanDown ^ 2)) = q11EdgeS004G019082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F00AtanDown ^ 2) 0 q11EdgeS004G019082F00AtanP0 q11EdgeS004G019082F00AtanP1 q11EdgeS004G019082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_056063098e134017 : q11EdgeS004G019082F00AtanP2 = N3.frac (306213147985372899339557268012525975055681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G019082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F00AtanP2_exact : (q11EdgeS004G019082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G019082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G019082F00AtanP2 = N3.frac (306213147985372899339557268012525975055681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_056063098e134017
  have hBridge2 : q11EdgeS004G019082F00AtanP1 = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_79c0afe91a947ed5
  have hBridge3 : q11EdgeS004G019082F00AtanDown = N3.frac (23523717679) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23523717679 : Int) * (23523717679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (553365293441297147041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F00AtanDown ^ 2) = (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) := pow_two q11EdgeS004G019082F00AtanDown
  have hBridge10 : (q11EdgeS004G019082F00AtanDown ^ 2) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (553365293441297147041 : Int) * (553365293441297147041 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (306213147985372899339557268012525975055681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F00AtanP1 * (q11EdgeS004G019082F00AtanDown ^ 2)) = N3.frac (306213147985372899339557268012525975055681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (306213147985372899339557268012525975055681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (306213147985372899339557268012525975055681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F00AtanP1 * (q11EdgeS004G019082F00AtanDown ^ 2)) = q11EdgeS004G019082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F00AtanDown ^ 2) 1 q11EdgeS004G019082F00AtanP1 q11EdgeS004G019082F00AtanP2 q11EdgeS004G019082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dba6f4963ee0ff51 : q11EdgeS004G019082F00AtanP3 = N3.frac (169447728490509222749682211381096059346761528923511756419389921) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G019082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F00AtanP3_exact : (q11EdgeS004G019082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G019082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G019082F00AtanP3 = N3.frac (169447728490509222749682211381096059346761528923511756419389921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dba6f4963ee0ff51
  have hBridge2 : q11EdgeS004G019082F00AtanP2 = N3.frac (306213147985372899339557268012525975055681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_056063098e134017
  have hBridge3 : q11EdgeS004G019082F00AtanDown = N3.frac (23523717679) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23523717679 : Int) * (23523717679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (553365293441297147041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F00AtanDown ^ 2) = (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) := pow_two q11EdgeS004G019082F00AtanDown
  have hBridge10 : (q11EdgeS004G019082F00AtanDown ^ 2) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (306213147985372899339557268012525975055681 : Int) * (553365293441297147041 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (169447728490509222749682211381096059346761528923511756419389921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F00AtanP2 * (q11EdgeS004G019082F00AtanDown ^ 2)) = N3.frac (169447728490509222749682211381096059346761528923511756419389921) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (169447728490509222749682211381096059346761528923511756419389921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (169447728490509222749682211381096059346761528923511756419389921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F00AtanP2 * (q11EdgeS004G019082F00AtanDown ^ 2)) = q11EdgeS004G019082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F00AtanDown ^ 2) 2 q11EdgeS004G019082F00AtanP2 q11EdgeS004G019082F00AtanP3 q11EdgeS004G019082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_41c4fefbb020eb17 : q11EdgeS004G019082F00AtanP4 = N3.frac (93766491999111882921519856002521288713431673443180542516481276530111542631050373761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G019082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F00AtanP4_exact : (q11EdgeS004G019082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G019082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G019082F00AtanP4 = N3.frac (93766491999111882921519856002521288713431673443180542516481276530111542631050373761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_41c4fefbb020eb17
  have hBridge2 : q11EdgeS004G019082F00AtanP3 = N3.frac (169447728490509222749682211381096059346761528923511756419389921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dba6f4963ee0ff51
  have hBridge3 : q11EdgeS004G019082F00AtanDown = N3.frac (23523717679) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23523717679 : Int) * (23523717679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (553365293441297147041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F00AtanDown ^ 2) = (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) := pow_two q11EdgeS004G019082F00AtanDown
  have hBridge10 : (q11EdgeS004G019082F00AtanDown ^ 2) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (169447728490509222749682211381096059346761528923511756419389921 : Int) * (553365293441297147041 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (93766491999111882921519856002521288713431673443180542516481276530111542631050373761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F00AtanP3 * (q11EdgeS004G019082F00AtanDown ^ 2)) = N3.frac (93766491999111882921519856002521288713431673443180542516481276530111542631050373761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93766491999111882921519856002521288713431673443180542516481276530111542631050373761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (93766491999111882921519856002521288713431673443180542516481276530111542631050373761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F00AtanP3 * (q11EdgeS004G019082F00AtanDown ^ 2)) = q11EdgeS004G019082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F00AtanDown ^ 2) 3 q11EdgeS004G019082F00AtanP3 q11EdgeS004G019082F00AtanP4 q11EdgeS004G019082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dc70ea740ae500a6 : q11EdgeS004G019082F00AtanP5 = N3.frac (51887122360049588239899357761181326225191494622469990668693557545704987165545196666601253774886025191201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G019082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F00AtanP5_exact : (q11EdgeS004G019082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G019082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G019082F00AtanP5 = N3.frac (51887122360049588239899357761181326225191494622469990668693557545704987165545196666601253774886025191201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dc70ea740ae500a6
  have hBridge2 : q11EdgeS004G019082F00AtanP4 = N3.frac (93766491999111882921519856002521288713431673443180542516481276530111542631050373761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_41c4fefbb020eb17
  have hBridge3 : q11EdgeS004G019082F00AtanDown = N3.frac (23523717679) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23523717679 : Int) * (23523717679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (553365293441297147041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F00AtanDown ^ 2) = (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) := pow_two q11EdgeS004G019082F00AtanDown
  have hBridge10 : (q11EdgeS004G019082F00AtanDown ^ 2) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93766491999111882921519856002521288713431673443180542516481276530111542631050373761 : Int) * (553365293441297147041 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (51887122360049588239899357761181326225191494622469990668693557545704987165545196666601253774886025191201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F00AtanP4 * (q11EdgeS004G019082F00AtanDown ^ 2)) = N3.frac (51887122360049588239899357761181326225191494622469990668693557545704987165545196666601253774886025191201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51887122360049588239899357761181326225191494622469990668693557545704987165545196666601253774886025191201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (51887122360049588239899357761181326225191494622469990668693557545704987165545196666601253774886025191201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F00AtanP4 * (q11EdgeS004G019082F00AtanDown ^ 2)) = q11EdgeS004G019082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F00AtanDown ^ 2) 4 q11EdgeS004G019082F00AtanP4 q11EdgeS004G019082F00AtanP5 q11EdgeS004G019082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1e3a57beea9affee : q11EdgeS004G019082F00AtanP6 = N3.frac (28712532690593330956558424483582299877709175683932751250883576653223759894039526057357042571619557912345156958710457836386241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G019082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F00AtanP6_exact : (q11EdgeS004G019082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G019082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G019082F00AtanP6 = N3.frac (28712532690593330956558424483582299877709175683932751250883576653223759894039526057357042571619557912345156958710457836386241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1e3a57beea9affee
  have hBridge2 : q11EdgeS004G019082F00AtanP5 = N3.frac (51887122360049588239899357761181326225191494622469990668693557545704987165545196666601253774886025191201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dc70ea740ae500a6
  have hBridge3 : q11EdgeS004G019082F00AtanDown = N3.frac (23523717679) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23523717679 : Int) * (23523717679 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (553365293441297147041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G019082F00AtanDown ^ 2) = (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanDown) := pow_two q11EdgeS004G019082F00AtanDown
  have hBridge10 : (q11EdgeS004G019082F00AtanDown ^ 2) = N3.frac (553365293441297147041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51887122360049588239899357761181326225191494622469990668693557545704987165545196666601253774886025191201 : Int) * (553365293441297147041 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (28712532690593330956558424483582299877709175683932751250883576653223759894039526057357042571619557912345156958710457836386241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G019082F00AtanP5 * (q11EdgeS004G019082F00AtanDown ^ 2)) = N3.frac (28712532690593330956558424483582299877709175683932751250883576653223759894039526057357042571619557912345156958710457836386241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28712532690593330956558424483582299877709175683932751250883576653223759894039526057357042571619557912345156958710457836386241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (28712532690593330956558424483582299877709175683932751250883576653223759894039526057357042571619557912345156958710457836386241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G019082F00AtanP5 * (q11EdgeS004G019082F00AtanDown ^ 2)) = q11EdgeS004G019082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G019082F00AtanDown ^ 2) 5 q11EdgeS004G019082F00AtanP5 q11EdgeS004G019082F00AtanP6 q11EdgeS004G019082F00AtanP5_exact hBridge19
def q11EdgeS004G019082F00AtanSeries : QI := ⟨((10481777845206797932147197570057771641749709391797733854788586469933375113729117251642053583383065144892579646462881917645917934975871587561806646129776253 : Rat) / (585 * 2 ^ 507)), ((10481777845429725593269338387767500989901076464637272338617344212576979261131450457064823094685786671867393716880039369520572091853511830573204191342176643 : Rat) / (585 * 2 ^ 507))⟩
def q11EdgeS004G019082F00AtanShifted : QI := ⟨((6726156489247066211703935425336501768951584355391796449526228090861437381942227132790483483963121046534952479094533183890060154058685389551285390719115645115498365946861 : Rat) / (55789947509765625 * 2 ^ 507)), ((6726156489268326250233556911537621721592550996039345099587332107686065594897258615554617558045713589976165381110589708018933115741251425703718587888678193415637457466387 : Rat) / (55789947509765625 * 2 ^ 507))⟩
def q11EdgeS004G019082F00AtanPositive : QI := ⟨((29992233606961915686741649542439331493659314640901234493249173457884109225936341559162252159163168295878068121955203169432348488515882704849852479193896735789106035919853 : Rat) / (55789947509765625 * 2 ^ 507)), ((29992233606983175725388149294364282195443208281832239289797504989170113958779539878494760151147172864136585284469956832961445370499634204963491248572891837491112631628819 : Rat) / (55789947509765625 * 2 ^ 507))⟩
def q11EdgeS004G019082F00AtanValue : QI := ⟨((705366592103 : Rat) / 549755813888), ((88170824013 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_8b7a87daa66a9461 : q11EdgeS004G019082F00AtanSeries.lo = N3.frac (10481777845206797932147197570057771641749709391797733854788586469933375113729117251642053583383065144892579646462881917645917934975871587561806646129776253) (((585 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94148d508aaa0f13 : q11EdgeS004G019082F00AtanSeries.hi = N3.frac (10481777845429725593269338387767500989901076464637272338617344212576979261131450457064823094685786671867393716880039369520572091853511830573204191342176643) (((585 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F00AtanSeries_exact : atser q11EdgeS004G019082F00AtanRatio = q11EdgeS004G019082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G019082F00AtanRatio q11EdgeS004G019082F00AtanDown q11EdgeS004G019082F00AtanUp q11EdgeS004G019082F00AtanH0 q11EdgeS004G019082F00AtanP6 q11EdgeS004G019082F00AtanSeries
    q11EdgeS004G019082F00AtanDown_exact q11EdgeS004G019082F00AtanUp_exact q11EdgeS004G019082F00AtanH0_exact q11EdgeS004G019082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F00AtanDown = N3.frac (23523717679) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G019082F00AtanUp = N3.frac (47047435359) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G019082F00AtanH0 = N3.frac (113408597124189984767123643220427847645750915738499713683306277685190790810244594639038362430671493993788338557578053241) (((45 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dc9899b9762ec66c
  have hBridge7 : q11EdgeS004G019082F00AtanP6 = N3.frac (28712532690593330956558424483582299877709175683932751250883576653223759894039526057357042571619557912345156958710457836386241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1e3a57beea9affee
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (23523717679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23523717679 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G019082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (23523717679 : Int) * (113408597124189984767123643220427847645750915738499713683306277685190790810244594639038362430671493993788338557578053241 : Int) * (((45 * 2 ^ 429 : Nat) : Int) : Int) = (2667791821120896503221127144003267053608269345788185055708430091554805802270941505224535349869596435103021055910936210447714947639 : Int) * 549755813888 * ((45 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanH0) = N3.frac (2667791821120896503221127144003267053608269345788185055708430091554805802270941505224535349869596435103021055910936210447714947639) (((45 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23523717679 : Int) * (28712532690593330956558424483582299877709175683932751250883576653223759894039526057357042571619557912345156958710457836386241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (675425512862575776422291391020831392884746874056645776847519356488191412962268765840231030357162618124798101099647070047983106884054639 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanP6) = N3.frac (675425512862575776422291391020831392884746874056645776847519356488191412962268765840231030357162618124798101099647070047983106884054639) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (675425512862575776422291391020831392884746874056645776847519356488191412962268765840231030357162618124798101099647070047983106884054639 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (675425512862575776422291391020831392884746874056645776847519356488191412962268765840231030357162618124798101099647070047983106884054639 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanP6) / (13 : Rat)) = N3.frac (675425512862575776422291391020831392884746874056645776847519356488191412962268765840231030357162618124798101099647070047983106884054639) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((45 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : ((2667791821120896503221127144003267053608269345788185055708430091554805802270941505224535349869596435103021055910936210447714947639 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (675425512862575776422291391020831392884746874056645776847519356488191412962268765840231030357162618124798101099647070047983106884054639 : Int) * ((45 * 2 ^ 429 : Nat) : Int)) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (10481777845206797932147197570057771641749709391797733854788586469933375113729117251642053583383065144892579646462881917645917934975871587561806646129776253 : Int) * ((45 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanH0) - ((q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanP6) / (13 : Rat))) = N3.frac (10481777845206797932147197570057771641749709391797733854788586469933375113729117251642053583383065144892579646462881917645917934975871587561806646129776253) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((45 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt37 : ((2667791821120896503221127144003267053608269345788185055708430091554805802270941505224535349869596435103021055910936210447714947639 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (675425512862575776422291391020831392884746874056645776847519356488191412962268765840231030357162618124798101099647070047983106884054639 : Int) * ((45 * 2 ^ 429 : Nat) : Int)) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (10481777845206797992935493727689591519755934583672559214415805135031495030005859335579280749987254070513372378607517548877747033944107891880286265694693763 : Int) * ((45 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanH0) + ((q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanP6) / (13 : Rat))) = N3.frac (10481777845206797992935493727689591519755934583672559214415805135031495030005859335579280749987254070513372378607517548877747033944107891880286265694693763) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((47047435359 : Int) * 549755813888 - (23523717679 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G019082F00AtanUp - q11EdgeS004G019082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt47 : ((10481777845206797992935493727689591519755934583672559214415805135031495030005859335579280749987254070513372378607517548877747033944107891880286265694693763 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 507 : Nat) : Int)) * (((585 * 2 ^ 507 : Nat) : Int) : Int) = (10481777845429725593269338387767500989901076464637272338617344212576979261131450457064823094685786671867393716880039369520572091853511830573204191342176643 : Int) * ((585 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanH0) + ((q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G019082F00AtanUp - q11EdgeS004G019082F00AtanDown)) = N3.frac (10481777845429725593269338387767500989901076464637272338617344212576979261131450457064823094685786671867393716880039369520572091853511830573204191342176643) (((585 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G019082F00AtanSeries.lo = N3.frac (10481777845206797932147197570057771641749709391797733854788586469933375113729117251642053583383065144892579646462881917645917934975871587561806646129776253) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b7a87daa66a9461
  have hBridge52 : q11EdgeS004G019082F00AtanSeries.hi = N3.frac (10481777845429725593269338387767500989901076464637272338617344212576979261131450457064823094685786671867393716880039369520572091853511830573204191342176643) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94148d508aaa0f13
  have hInt53 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt54 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (10481777845206797932147197570057771641749709391797733854788586469933375113729117251642053583383065144892579646462881917645917934975871587561806646129776253 : Int) * ((585 * 2 ^ 507 : Nat) : Int) = (10481777845206797932147197570057771641749709391797733854788586469933375113729117251642053583383065144892579646462881917645917934975871587561806646129776253 : Int) * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanH0) - ((q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanP6) / (13 : Rat))) = q11EdgeS004G019082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt58 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (10481777845429725593269338387767500989901076464637272338617344212576979261131450457064823094685786671867393716880039369520572091853511830573204191342176643 : Int) * ((585 * 2 ^ 507 : Nat) : Int) = (10481777845429725593269338387767500989901076464637272338617344212576979261131450457064823094685786671867393716880039369520572091853511830573204191342176643 : Int) * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanH0) + ((q11EdgeS004G019082F00AtanDown * q11EdgeS004G019082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G019082F00AtanUp - q11EdgeS004G019082F00AtanDown)) = q11EdgeS004G019082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d3d23b5a43e3b203 : q11EdgeS004G019082F00AtanShifted.lo = N3.frac (6726156489247066211703935425336501768951584355391796449526228090861437381942227132790483483963121046534952479094533183890060154058685389551285390719115645115498365946861) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e62d1af52b72e8d : q11EdgeS004G019082F00AtanShifted.hi = N3.frac (6726156489268326250233556911537621721592550996039345099587332107686065594897258615554617558045713589976165381110589708018933115741251425703718587888678193415637457466387) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F00AtanShifted_exact : atanS q11EdgeS004G019082F00AtanReduced = q11EdgeS004G019082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G019082F00AtanReduced q11EdgeS004G019082F00AtanRatio q11EdgeS004G019082F00AtanIndex q11EdgeS004G019082F00AtanSeries q11EdgeS004G019082F00AtanShifted
    q11EdgeS004G019082F00AtanIndex_exact q11EdgeS004G019082F00AtanRatio_exact q11EdgeS004G019082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G019082F00AtanSeries.lo = N3.frac (10481777845206797932147197570057771641749709391797733854788586469933375113729117251642053583383065144892579646462881917645917934975871587561806646129776253) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b7a87daa66a9461
  have hBridge9 : q11EdgeS004G019082F00AtanSeries.hi = N3.frac (10481777845429725593269338387767500989901076464637272338617344212576979261131450457064823094685786671867393716880039369520572091853511830573204191342176643) (((585 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94148d508aaa0f13
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt12 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt13 : ((244978663126864154172 : Int) * ((585 * 2 ^ 507 : Nat) : Int) + (10481777845206797932147197570057771641749709391797733854788586469933375113729117251642053583383065144892579646462881917645917934975871587561806646129776253 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (6726156489247066211703935425336501768951584355391796449526228090861437381942227132790483483963121046534952479094533183890060154058685389551285390719115645115498365946861 : Int) * 1000000000000000000000 * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G019082F00AtanSeries.lo) = N3.frac (6726156489247066211703935425336501768951584355391796449526228090861437381942227132790483483963121046534952479094533183890060154058685389551285390719115645115498365946861) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((585 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt17 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt18 : ((244978663126864154174 : Int) * ((585 * 2 ^ 507 : Nat) : Int) + (10481777845429725593269338387767500989901076464637272338617344212576979261131450457064823094685786671867393716880039369520572091853511830573204191342176643 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (6726156489268326250233556911537621721592550996039345099587332107686065594897258615554617558045713589976165381110589708018933115741251425703718587888678193415637457466387 : Int) * 1000000000000000000000 * ((585 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G019082F00AtanSeries.hi) = N3.frac (6726156489268326250233556911537621721592550996039345099587332107686065594897258615554617558045713589976165381110589708018933115741251425703718587888678193415637457466387) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G019082F00AtanShifted.lo = N3.frac (6726156489247066211703935425336501768951584355391796449526228090861437381942227132790483483963121046534952479094533183890060154058685389551285390719115645115498365946861) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d3d23b5a43e3b203
  have hBridge21 : q11EdgeS004G019082F00AtanShifted.hi = N3.frac (6726156489268326250233556911537621721592550996039345099587332107686065594897258615554617558045713589976165381110589708018933115741251425703718587888678193415637457466387) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e62d1af52b72e8d
  have hInt22 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt23 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt24 : (6726156489247066211703935425336501768951584355391796449526228090861437381942227132790483483963121046534952479094533183890060154058685389551285390719115645115498365946861 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (6726156489247066211703935425336501768951584355391796449526228090861437381942227132790483483963121046534952479094533183890060154058685389551285390719115645115498365946861 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G019082F00AtanSeries.lo) = q11EdgeS004G019082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt27 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt28 : (6726156489268326250233556911537621721592550996039345099587332107686065594897258615554617558045713589976165381110589708018933115741251425703718587888678193415637457466387 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (6726156489268326250233556911537621721592550996039345099587332107686065594897258615554617558045713589976165381110589708018933115741251425703718587888678193415637457466387 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G019082F00AtanSeries.hi) = q11EdgeS004G019082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G019082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_db81fbcbfd4daeb3 : q11EdgeS004G019082F00AtanPositive.lo = N3.frac (29992233606961915686741649542439331493659314640901234493249173457884109225936341559162252159163168295878068121955203169432348488515882704849852479193896735789106035919853) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e80196e7084dedb8 : q11EdgeS004G019082F00AtanPositive.hi = N3.frac (29992233606983175725388149294364282195443208281832239289797504989170113958779539878494760151147172864136585284469956832961445370499634204963491248572891837491112631628819) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G019082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G019082F00AtanPositive_exact : atanP q11EdgeS004G019082F00AtanMagnitude = q11EdgeS004G019082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G019082F00AtanMagnitude q11EdgeS004G019082F00AtanReduced q11EdgeS004G019082F00AtanShifted q11EdgeS004G019082F00AtanPositive
    q11EdgeS004G019082F00AtanReduced_exact q11EdgeS004G019082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F00AtanMagnitude = N3.frac (591500725901121260349) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (1 : Int) * 175057792790000000000 < (591500725901121260349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416442933111121260348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G019082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G019082F00AtanShifted.lo = N3.frac (6726156489247066211703935425336501768951584355391796449526228090861437381942227132790483483963121046534952479094533183890060154058685389551285390719115645115498365946861) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d3d23b5a43e3b203
  have hBridge24 : q11EdgeS004G019082F00AtanShifted.hi = N3.frac (6726156489268326250233556911537621721592550996039345099587332107686065594897258615554617558045713589976165381110589708018933115741251425703718587888678193415637457466387) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e62d1af52b72e8d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt32 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt33 : ((157079632679489661923 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) - (6726156489268326250233556911537621721592550996039345099587332107686065594897258615554617558045713589976165381110589708018933115741251425703718587888678193415637457466387 : Int) * 100000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (29992233606961915686741649542439331493659314640901234493249173457884109225936341559162252159163168295878068121955203169432348488515882704849852479193896735789106035919853 : Int) * 100000000000000000000 * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082F00AtanShifted.hi) = N3.frac (29992233606961915686741649542439331493659314640901234493249173457884109225936341559162252159163168295878068121955203169432348488515882704849852479193896735789106035919853) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt42 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt43 : ((314159265358979323847 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) - (6726156489247066211703935425336501768951584355391796449526228090861437381942227132790483483963121046534952479094533183890060154058685389551285390719115645115498365946861 : Int) * 200000000000000000000) * (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) = (29992233606983175725388149294364282195443208281832239289797504989170113958779539878494760151147172864136585284469956832961445370499634204963491248572891837491112631628819 : Int) * 200000000000000000000 * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082F00AtanShifted.lo) = N3.frac (29992233606983175725388149294364282195443208281832239289797504989170113958779539878494760151147172864136585284469956832961445370499634204963491248572891837491112631628819) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G019082F00AtanPositive.lo = N3.frac (29992233606961915686741649542439331493659314640901234493249173457884109225936341559162252159163168295878068121955203169432348488515882704849852479193896735789106035919853) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db81fbcbfd4daeb3
  have hBridge46 : q11EdgeS004G019082F00AtanPositive.hi = N3.frac (29992233606983175725388149294364282195443208281832239289797504989170113958779539878494760151147172864136585284469956832961445370499634204963491248572891837491112631628819) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e80196e7084dedb8
  have hInt47 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt48 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt49 : (29992233606961915686741649542439331493659314640901234493249173457884109225936341559162252159163168295878068121955203169432348488515882704849852479193896735789106035919853 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (29992233606961915686741649542439331493659314640901234493249173457884109225936341559162252159163168295878068121955203169432348488515882704849852479193896735789106035919853 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G019082F00AtanShifted.hi) = q11EdgeS004G019082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt52 : (((55789947509765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt53 : (29992233606983175725388149294364282195443208281832239289797504989170113958779539878494760151147172864136585284469956832961445370499634204963491248572891837491112631628819 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) = (29992233606983175725388149294364282195443208281832239289797504989170113958779539878494760151147172864136585284469956832961445370499634204963491248572891837491112631628819 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G019082F00AtanShifted.lo) = q11EdgeS004G019082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G019082F00AtanValue_exact : atanI q11EdgeS004G019082F00AtanArgument = q11EdgeS004G019082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G019082F00AtanArgument q11EdgeS004G019082F00AtanMagnitude q11EdgeS004G019082F00AtanPositive q11EdgeS004G019082F00AtanValue
    q11EdgeS004G019082F00AtanMagnitude_exact q11EdgeS004G019082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F00AtanArgument = N3.frac (591500725901121260349) (175057792790000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (175057792790000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175057792789999999999 rfl
  have hInt7 : (0 : Int) * 175057792790000000000 ≤ (591500725901121260349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 591500725901121260349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G019082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G019082F00AtanPositive.lo = N3.frac (29992233606961915686741649542439331493659314640901234493249173457884109225936341559162252159163168295878068121955203169432348488515882704849852479193896735789106035919853) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db81fbcbfd4daeb3
  have hBridge10 : q11EdgeS004G019082F00AtanPositive.hi = N3.frac (29992233606983175725388149294364282195443208281832239289797504989170113958779539878494760151147172864136585284469956832961445370499634204963491248572891837491112631628819) (((55789947509765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e80196e7084dedb8
  have hInt11 : 0 < ((55789947509765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt12 : (1410733184206 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) ≤ (29992233606961915686741649542439331493659314640901234493249173457884109225936341559162252159163168295878068121955203169432348488515882704849852479193896735789106035919853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17799691845417487404404140980843866627343064576979517390303668433324074650098713924241610886060248809233494464756825005981681437010722654603324295004973402104297504636928 rfl
  have hInt13 : (29992233606961915686741649542439331493659314640901234493249173457884109225936341559162252159163168295878068121955203169432348488515882704849852479193896735789106035919853 : Int) * 1099511627776 < ((1410733184206 : Int)+1) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5575961299348662424181259075847362670102438315295786587329698880350708930183691039219241213679179070811289595480267786259433004875788025770176542883026597895702495363071 rfl
  have hBridge14 : (rdn q11EdgeS004G019082F00AtanPositive.lo) = N3.frac (1410733184206) 1099511627776 := root129_rdn_cert (1410733184206 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((55789947509765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt16 : ((1410733184208 : Int)-1) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) < (29992233606983175725388149294364282195443208281832239289797504989170113958779539878494760151147172864136585284469956832961445370499634204963491248572891837491112631628819 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17799698399444947659601476431115081449201905644823921633852035535714283729089621019642781387263127861818240607056449662901346868153024272590192392620913535557840922476543 rfl
  have hInt17 : (29992233606983175725388149294364282195443208281832239289797504989170113958779539878494760151147172864136585284469956832961445370499634204963491248572891837491112631628819 : Int) * 1099511627776 ≤ (1410733184208 : Int) * ((55789947509765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5575954745321202168983923625576147848243597247451382343781331777960499851192783943818070712476300018226543453180643129339767573733486407783308445267086464442159077523456 rfl
  have hBridge18 : (rup q11EdgeS004G019082F00AtanPositive.hi) = N3.frac (1410733184208) 1099511627776 := root129_rup_cert (1410733184208 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G019082F00AtanValue.lo = N3.frac (705366592103) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G019082F00AtanValue.hi = N3.frac (88170824013) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1410733184206 : Int) * 549755813888 = (705366592103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G019082F00AtanPositive.lo) = q11EdgeS004G019082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1410733184208 : Int) * 68719476736 = (88170824013 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G019082F00AtanPositive.hi) = q11EdgeS004G019082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G019082F00 : EV := ⟨⟨((1048934053449 : Rat) / 1099511627776), ((524467026727 : Rat) / 549755813888)⟩, ⟨((1088481272023 : Rat) / 1099511627776), ((136060159003 : Rat) / 137438953472)⟩, ⟨((705366592103 : Rat) / 549755813888), ((88170824013 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS004G019082F00AtU_exact : edge q11EdgeS004G019082F00U q11EdgeS004G019082Y = q11EdgeS004G019082F00 := by
  refine q11Edge082_exact q11EdgeS004G019082F00U q11EdgeS004G019082Y q11EdgeS004G019082F00LogArgument q11EdgeS004G019082F00AtanArgument q11EdgeS004G019082F00LogValue q11EdgeS004G019082F00AtanValue q11EdgeS004G019082F00
    q11EdgeS004G019082F00LogArgument_exact q11EdgeS004G019082F00AtanArgument_exact q11EdgeS004G019082F00LogValue_exact q11EdgeS004G019082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G019082F00U = N3.frac (591500725901121260349) (229218770443457005000) := rfl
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
  have hInt18 : (0 : Int) * 229218770443457005000 ≤ (591500725901121260349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 591500725901121260349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G019082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (45843754088691401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45843754088691400 rfl
  have hInt22 : (0 : Int) * 45843754088691401 ≤ (35011558558000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35011558558000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G019082F00LogValue.lo = N3.frac (1088481272023) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G019082F00LogValue.hi = N3.frac (136060159003) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1088481272023 : Int) * (1099511627776 : Int) = (1088481272023 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F00LogValue.lo) = N3.frac (1088481272023) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (136060159003 : Int) * (137438953472 : Int) = (136060159003 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F00LogValue.hi) = N3.frac (136060159003) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G019082F00AtanValue.lo = N3.frac (705366592103) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G019082F00AtanValue.hi = N3.frac (88170824013) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1088481272023 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-11030355753 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F00LogValue.lo) - (1 : Rat)) = N3.frac (-11030355753) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (252028703407098688936219770880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (591500725901121260349 : Int) * (-11030355753 : Int) * (252028703407098688936219770880000 : Int) = (-6524463434847109003241202937797 : Int) * 229218770443457005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F00LogValue.lo) - (1 : Rat))) = N3.frac (-6524463434847109003241202937797) (252028703407098688936219770880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1742455084396423457800192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35011558558000000 : Int) * (705366592103 : Int) * (1742455084396423457800192 : Int) = (1707410380549715491390625 : Int) * 45843754088691401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G019082Y * q11EdgeS004G019082F00AtanValue.lo) = N3.frac (1707410380549715491390625) (1742455084396423457800192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (252028703407098688936219770880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1742455084396423457800192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (252028703407098688936219770880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6524463434847109003241202937797 : Int) * 1742455084396423457800192 + (1707410380549715491390625 : Int) * 252028703407098688936219770880000) * (252028703407098688936219770880000 : Int) = (240435374007863739671498797062203 : Int) * 252028703407098688936219770880000 * 1742455084396423457800192 := rfl
  have hBridge57 : ((q11EdgeS004G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F00AtanValue.lo)) = N3.frac (240435374007863739671498797062203) (252028703407098688936219770880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((136060159003 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-1378794469 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F00LogValue.hi) - (1 : Rat)) = N3.frac (-1378794469) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (229218770443457005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (31503587925887336117027471360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (591500725901121260349 : Int) * (-1378794469 : Int) * (31503587925887336117027471360000 : Int) = (-815557929281951034667510209681 : Int) * 229218770443457005000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F00LogValue.hi) - (1 : Rat))) = N3.frac (-815557929281951034667510209681) (31503587925887336117027471360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45843754088691401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (24612178067099481341427712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (35011558558000000 : Int) * (88170824013 : Int) * (24612178067099481341427712 : Int) = (24117171625298922291046875 : Int) * 45843754088691401 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS004G019082Y * q11EdgeS004G019082F00AtanValue.hi) = N3.frac (24117171625298922291046875) (24612178067099481341427712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (31503587925887336117027471360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (24612178067099481341427712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (31503587925887336117027471360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-815557929281951034667510209681 : Int) * 24612178067099481341427712 + (24117171625298922291046875 : Int) * 31503587925887336117027471360000) * (31503587925887336117027471360000 : Int) = (30054421751100669497872489790319 : Int) * 31503587925887336117027471360000 * 24612178067099481341427712 := rfl
  have hBridge77 : ((q11EdgeS004G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F00AtanValue.hi)) = N3.frac (30054421751100669497872489790319) (31503587925887336117027471360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (252028703407098688936219770880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1048934053449 : Int) * 252028703407098688936219770880000 ≤ (240435374007863739671498797062203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13796843973775771236253489430528 rfl
  have hInt80 : (240435374007863739671498797062203 : Int) * 1099511627776 < ((1048934053449 : Int)+1) * 252028703407098688936219770880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238231859433322917699966281449471 rfl
  have hBridge81 : (rdn ((q11EdgeS004G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F00AtanValue.lo))) = N3.frac (1048934053449) 1099511627776 := root129_rdn_cert (1048934053449 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (31503587925887336117027471360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1048934053454 : Int)-1) * 31503587925887336117027471360000 < (30054421751100669497872489790319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5125014215302711243918010220543 rfl
  have hInt84 : (30054421751100669497872489790319 : Int) * 1099511627776 ≤ (1048934053454 : Int) * 31503587925887336117027471360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26378573710584624873109461139456 rfl
  have hBridge85 : (rup ((q11EdgeS004G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F00AtanValue.hi))) = N3.frac (1048934053454) 1099511627776 := root129_rup_cert (1048934053454 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G019082F00.g.lo = N3.frac (1048934053449) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1048934053449 : Int) * 1099511627776 = (1048934053449 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F00AtanValue.lo))) = q11EdgeS004G019082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G019082F00.g.hi = N3.frac (524467026727) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1048934053454 : Int) * 549755813888 = (524467026727 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G019082Y * q11EdgeS004G019082F00AtanValue.hi))) = q11EdgeS004G019082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G019082F00.l.lo = N3.frac (1088481272023) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1088481272023 : Int) * 1099511627776 = (1088481272023 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F00LogValue.lo) = q11EdgeS004G019082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G019082F00.l.hi = N3.frac (136060159003) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (136060159003 : Int) * 137438953472 = (136060159003 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G019082F00LogValue.hi) = q11EdgeS004G019082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G019082F00.a.lo = N3.frac (705366592103) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (705366592103 : Int) * 549755813888 = (705366592103 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G019082F00AtanValue.lo = q11EdgeS004G019082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G019082F00.a.hi = N3.frac (88170824013) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (88170824013 : Int) * 68719476736 = (88170824013 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS004G019082F00AtanValue.hi = q11EdgeS004G019082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G019082F00_exact : edge (q11EdgeS004G019082X + frequencyEdge 0) q11EdgeS004G019082Y = q11EdgeS004G019082F00 := by
  rw [q11EdgeS004G019082F00U_exact]
  exact q11EdgeS004G019082F00AtU_exact

end Li2Lean.P0.Q11Data
end
