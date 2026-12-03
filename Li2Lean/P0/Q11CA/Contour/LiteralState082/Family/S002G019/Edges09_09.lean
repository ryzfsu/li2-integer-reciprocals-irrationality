/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G019.Coordinates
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
def q11EdgeS002G019082F00U : Rat := ((3635556491582094253221 : Rat) / 1257308437913362645000)
def q11EdgeS002G019082F00LogArgument : Rat := ((13265178727561537470987267134654913668874841 : Rat) / 1580824508048140089032503051281396025000000)
def q11EdgeS002G019082F00AtanArgument : Rat := ((3635556491582094253221 : Rat) / 218878331675000000000)
theorem q11EdgeS002G019082F00U_exact : q11EdgeS002G019082X + frequencyEdge 0 = q11EdgeS002G019082F00U := by
  have hBridge1 : q11EdgeS002G019082X = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006902272625412930721 : Int) * 2 + (1 : Int) * 1257308437913362645000) * (1257308437913362645000 : Int) = (3635556491582094253221 : Int) * 1257308437913362645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G019082X + frequencyEdge 0) = N3.frac (3635556491582094253221) (1257308437913362645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G019082F00U = N3.frac (3635556491582094253221) (1257308437913362645000) := rfl
  have hInt9 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3635556491582094253221 : Int) * 1257308437913362645000 = (3635556491582094253221 : Int) * 1257308437913362645000 := rfl
  have hBridge12 : (q11EdgeS002G019082X + frequencyEdge 0) = q11EdgeS002G019082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G019082F00LogArgument_exact : q11EdgeS002G019082F00U ^ 2 + q11EdgeS002G019082Y ^ 2 = q11EdgeS002G019082F00LogArgument := by
  have hBridge1 : q11EdgeS002G019082F00U = N3.frac (3635556491582094253221) (1257308437913362645000) := rfl
  have hInt2 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3635556491582094253221 : Int) * (3635556491582094253221 : Int) * (1580824508048140089032503051281396025000000 : Int) = (13217271003484706162681642134654913668874841 : Int) * 1257308437913362645000 * 1257308437913362645000 := rfl
  have hBridge6 : (q11EdgeS002G019082F00U * q11EdgeS002G019082F00U) = N3.frac (13217271003484706162681642134654913668874841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F00U ^ 2) = (q11EdgeS002G019082F00U * q11EdgeS002G019082F00U) := pow_two q11EdgeS002G019082F00U
  have hBridge8 : (q11EdgeS002G019082F00U ^ 2) = N3.frac (13217271003484706162681642134654913668874841) (1580824508048140089032503051281396025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt10 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43775666335000000 : Int) * (43775666335000000 : Int) * (63232980321925603561300122051255841 : Int) = (1916308963073252332225000000000000 : Int) * 251461687582672529 * 251461687582672529 := rfl
  have hBridge14 : (q11EdgeS002G019082Y * q11EdgeS002G019082Y) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G019082Y ^ 2) = (q11EdgeS002G019082Y * q11EdgeS002G019082Y) := pow_two q11EdgeS002G019082Y
  have hBridge16 : (q11EdgeS002G019082Y ^ 2) = N3.frac (1916308963073252332225000000000000) (63232980321925603561300122051255841) := hBridge15.trans hBridge14
  have hInt17 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63232980321925603561300122051255841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((13217271003484706162681642134654913668874841 : Int) * 63232980321925603561300122051255841 + (1916308963073252332225000000000000 : Int) * 1580824508048140089032503051281396025000000) * (1580824508048140089032503051281396025000000 : Int) = (13265178727561537470987267134654913668874841 : Int) * 1580824508048140089032503051281396025000000 * 63232980321925603561300122051255841 := rfl
  have hBridge21 : ((q11EdgeS002G019082F00U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = N3.frac (13265178727561537470987267134654913668874841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G019082F00LogArgument = N3.frac (13265178727561537470987267134654913668874841) (1580824508048140089032503051281396025000000) := rfl
  have hInt23 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13265178727561537470987267134654913668874841 : Int) * 1580824508048140089032503051281396025000000 = (13265178727561537470987267134654913668874841 : Int) * 1580824508048140089032503051281396025000000 := rfl
  have hBridge26 : ((q11EdgeS002G019082F00U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = q11EdgeS002G019082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G019082F00AtanArgument_exact : q11EdgeS002G019082F00U / q11EdgeS002G019082Y = q11EdgeS002G019082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G019082F00U = N3.frac (3635556491582094253221) (1257308437913362645000) := rfl
  have hBridge2 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43775666335000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3635556491582094253221 : Int) * 251461687582672529 * (218878331675000000000 : Int) = (3635556491582094253221 : Int) * 1257308437913362645000 * (43775666335000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G019082F00U / q11EdgeS002G019082Y) = N3.frac (3635556491582094253221) (218878331675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G019082F00AtanArgument = N3.frac (3635556491582094253221) (218878331675000000000) := rfl
  have hInt10 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3635556491582094253221 : Int) * 218878331675000000000 = (3635556491582094253221 : Int) * 218878331675000000000 := rfl
  have hBridge13 : (q11EdgeS002G019082F00U / q11EdgeS002G019082Y) = q11EdgeS002G019082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G019082F00LogK : Int := 3
def q11EdgeS002G019082F00LogDown : Rat := ((1153292014801 : Rat) / 1099511627776)
def q11EdgeS002G019082F00LogUp : Rat := ((576646007401 : Rat) / 549755813888)
def q11EdgeS002G019082F00LogY : Rat := ((53780387025 : Rat) / 2252803642577)
theorem q11EdgeS002G019082F00LogK_exact : logRed q11EdgeS002G019082F00LogArgument = q11EdgeS002G019082F00LogK := by
  have hBridge1 : q11EdgeS002G019082F00LogArgument = N3.frac (13265178727561537470987267134654913668874841) (1580824508048140089032503051281396025000000) := rfl
  have hInt2 : (1580824508048140089032503051281396025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-790087740235169275294366718307045315793239 : Int) * 13265178727561537470987267134654913668874841 + (6629866269985466955373045483314046414390741 : Int) * 1580824508048140089032503051281396025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G019082F00LogArgument.num = (13265178727561537470987267134654913668874841 : Int) ∧ q11EdgeS002G019082F00LogArgument.den = (1580824508048140089032503051281396025000000 : Nat) := N3.canonical hInt2 (-790087740235169275294366718307045315793239) (6629866269985466955373045483314046414390741) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13265178727561537470987267134654913668874841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13265178727561537470987267134654913668874841 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13265178727561537470987267134654913668874841 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1580824508048140089032503051281396025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1580824508048140089032503051281396025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1580824508048140089032503051281396025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12646596064385120712260024410251168200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13265178727561537470987267134654913668874841 : Int) * 1 * (12646596064385120712260024410251168200000000 : Int) = (13265178727561537470987267134654913668874841 : Int) * 1580824508048140089032503051281396025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G019082F00LogArgument / pow2z (3 : Int)) = N3.frac (13265178727561537470987267134654913668874841) (12646596064385120712260024410251168200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12646596064385120712260024410251168200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12646596064385120712260024410251168199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13265178727561537470987267134654913668874841 : Int) * 3 ≤ (4 : Int) * 12646596064385120712260024410251168200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10790848074855870436078296237039931793375477 rfl
  have hBridge42 : (q11EdgeS002G019082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12646596064385120712260024410251168200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12646596064385120712260024410251168199999999 rfl
  have hInt45 : (2 : Int) * 12646596064385120712260024410251168200000000 ≤ (13265178727561537470987267134654913668874841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14502344053914370988441752583462404606624523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G019082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G019082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G019082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13265178727561537470987267134654913668874841 : Int) - (Nat.log2 1580824508048140089032503051281396025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G019082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G019082F00LogDown_exact : rdn (q11EdgeS002G019082F00LogArgument / pow2z q11EdgeS002G019082F00LogK) = q11EdgeS002G019082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G019082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G019082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F00LogArgument = N3.frac (13265178727561537470987267134654913668874841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12646596064385120712260024410251168200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13265178727561537470987267134654913668874841 : Int) * 1 * (12646596064385120712260024410251168200000000 : Int) = (13265178727561537470987267134654913668874841 : Int) * 1580824508048140089032503051281396025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F00LogArgument / pow2z q11EdgeS002G019082F00LogK) = N3.frac (13265178727561537470987267134654913668874841) (12646596064385120712260024410251168200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12646596064385120712260024410251168200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1153292014801 : Int) * 12646596064385120712260024410251168200000000 ≤ (13265178727561537470987267134654913668874841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11641514486468726686159936259388166123183616 rfl
  have hInt18 : (13265178727561537470987267134654913668874841 : Int) * 1099511627776 < ((1153292014801 : Int)+1) * 12646596064385120712260024410251168200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005081577916394026100088150863002076816383 rfl
  have hBridge19 : (rdn (q11EdgeS002G019082F00LogArgument / pow2z q11EdgeS002G019082F00LogK)) = N3.frac (1153292014801) 1099511627776 := root129_rdn_cert (1153292014801 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082F00LogDown = N3.frac (1153292014801) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1153292014801 : Int) * 1099511627776 = (1153292014801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G019082F00LogArgument / pow2z q11EdgeS002G019082F00LogK)) = q11EdgeS002G019082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082F00LogUp_exact : rup (q11EdgeS002G019082F00LogArgument / pow2z q11EdgeS002G019082F00LogK) = q11EdgeS002G019082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G019082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G019082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F00LogArgument = N3.frac (13265178727561537470987267134654913668874841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12646596064385120712260024410251168200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13265178727561537470987267134654913668874841 : Int) * 1 * (12646596064385120712260024410251168200000000 : Int) = (13265178727561537470987267134654913668874841 : Int) * 1580824508048140089032503051281396025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F00LogArgument / pow2z q11EdgeS002G019082F00LogK) = N3.frac (13265178727561537470987267134654913668874841) (12646596064385120712260024410251168200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12646596064385120712260024410251168200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1153292014802 : Int)-1) * 12646596064385120712260024410251168200000000 < (13265178727561537470987267134654913668874841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11641514486468726686159936259388166123183615 rfl
  have hInt18 : (13265178727561537470987267134654913668874841 : Int) * 1099511627776 ≤ (1153292014802 : Int) * 12646596064385120712260024410251168200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1005081577916394026100088150863002076816384 rfl
  have hBridge19 : (rup (q11EdgeS002G019082F00LogArgument / pow2z q11EdgeS002G019082F00LogK)) = N3.frac (1153292014802) 1099511627776 := root129_rup_cert (1153292014802 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082F00LogUp = N3.frac (576646007401) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1153292014802 : Int) * 549755813888 = (576646007401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G019082F00LogArgument / pow2z q11EdgeS002G019082F00LogK)) = q11EdgeS002G019082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082F00LogY_exact : logCoordinate q11EdgeS002G019082F00LogDown = q11EdgeS002G019082F00LogY := by
  have hBridge1 : q11EdgeS002G019082F00LogDown = N3.frac (1153292014801) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1153292014801 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (53780387025 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G019082F00LogDown - (1 : Rat)) = N3.frac (53780387025) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1153292014801 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2252803642577 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G019082F00LogDown + (1 : Rat)) = N3.frac (2252803642577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53780387025 : Int) * 1099511627776 * (2252803642577 : Int) = (53780387025 : Int) * 1099511627776 * (2252803642577 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G019082F00LogDown - (1 : Rat)) / (q11EdgeS002G019082F00LogDown + (1 : Rat))) = N3.frac (53780387025) (2252803642577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G019082F00LogDown = ((q11EdgeS002G019082F00LogDown - (1 : Rat)) / (q11EdgeS002G019082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G019082F00LogDown = N3.frac (53780387025) (2252803642577) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G019082F00LogY = N3.frac (53780387025) (2252803642577) := rfl
  have hInt23 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53780387025 : Int) * 2252803642577 = (53780387025 : Int) * 2252803642577 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G019082F00LogDown = q11EdgeS002G019082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G019082F00LogH0 : Rat := ((259302464381900874202405912053558729191359016230938601775764039773832905651537250814912240277659156887266625747433973807224348 : Rat) / 259253197784021801800693894886506016927911718485968237171725960003367859301254737964859208986984532166584700947903673433524973)
def q11EdgeS002G019082F00LogH1 : Rat := ((51100597849431443356648746458632667378578996972565888646118343347102009017365834528014705646079939437 : Rat) / 153249369814800117901780429330394358558507462113176928399816954540228771713396236476373919298245534311)
def q11EdgeS002G019082F00LogH2 : Rat := ((10069492795808539552936240816519989399155990762468946525656675563151019333728 : Rat) / 50326968104659427980833249725747266252178239245162419162437929631721435559265)
def q11EdgeS002G019082F00LogH3 : Rat := ((283451392903217480821807015358741292445696517800951 : Rat) / 1983280235345777610451035309757312388398961101654157)
def q11EdgeS002G019082F00LogH4 : Rat := ((55852397742347224334365844 : Rat) / 502437300948811757152891971)
def q11EdgeS002G019082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082F00LogP1 : Rat := ((2892330028558788350625 : Rat) / 5075124252008199567200929)
def q11EdgeS002G019082F00LogP2 : Rat := ((8365572994102881435930804555794207937890625 : Rat) / 25756886173321787148714744282562498550635858463041)
def q11EdgeS002G019082F00LogP3 : Rat := ((24195997976944215633874216116066494896598494907729684785400390625 : Rat) / 130719397674440072677488960326616275979683738299123166655682934108367365089)
def q11EdgeS002G019082F00LogP4 : Rat := ((69982811519663448360023944279147568536352172127326909504136017932202228857574462890625 : Rat) / 663417185345455055851863330434607612807391610879553802596610192814843167590459898166120862762967681)
def q11EdgeS002G019082F00LogP5 : Rat := ((202413387241292483966897596901774967730131171430299635348416296113649776769281460801799179344272613525390625 : Rat) / 3366924646545737685723297336188389830232619720596990093139298181861920250665645947595574142688110807358242869453294460175649)
def q11EdgeS002G019082F00LogP6 : Rat := ((585446318100288575709147723529115470935608331859503941754110950879929439336507553370554951491024983375790907869398593902587890625 : Rat) / 17087560928368408680944476369320996115667425782993356311078357365133802517642679936115142952012125604177988280453022117956723342552868068332615977921)
theorem q11EdgeS002G019082F00LogH6_exact : hsum (q11EdgeS002G019082F00LogY ^ 2) 6 0 = q11EdgeS002G019082F00LogH6 := by
  have hBridge1 : q11EdgeS002G019082F00LogY = N3.frac (53780387025) (2252803642577) := rfl
  have hInt2 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53780387025 : Int) * (53780387025 : Int) * (5075124252008199567200929 : Int) = (2892330028558788350625 : Int) * 2252803642577 * 2252803642577 := rfl
  have hBridge6 : (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) = N3.frac (2892330028558788350625) (5075124252008199567200929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F00LogY ^ 2) = (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) := pow_two q11EdgeS002G019082F00LogY
  have hBridge8 : (q11EdgeS002G019082F00LogY ^ 2) = N3.frac (2892330028558788350625) (5075124252008199567200929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G019082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G019082F00LogH5_exact : hsum (q11EdgeS002G019082F00LogY ^ 2) 5 1 = q11EdgeS002G019082F00LogH5 := by
  have hBridge1 : q11EdgeS002G019082F00LogY = N3.frac (53780387025) (2252803642577) := rfl
  have hInt2 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53780387025 : Int) * (53780387025 : Int) * (5075124252008199567200929 : Int) = (2892330028558788350625 : Int) * 2252803642577 * 2252803642577 := rfl
  have hBridge6 : (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) = N3.frac (2892330028558788350625) (5075124252008199567200929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F00LogY ^ 2) = (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) := pow_two q11EdgeS002G019082F00LogY
  have hBridge8 : (q11EdgeS002G019082F00LogY ^ 2) = N3.frac (2892330028558788350625) (5075124252008199567200929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2892330028558788350625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5075124252008199567200929 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G019082F00LogY ^ 2) * q11EdgeS002G019082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082F00LogY ^ 2) * q11EdgeS002G019082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082F00LogY ^ 2) * q11EdgeS002G019082F00LogH6)) = q11EdgeS002G019082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F00LogY ^ 2) 5 0 q11EdgeS002G019082F00LogH6 q11EdgeS002G019082F00LogH5 q11EdgeS002G019082F00LogH6_exact hBridge32
theorem q11EdgeS002G019082F00LogH4_exact : hsum (q11EdgeS002G019082F00LogY ^ 2) 4 2 = q11EdgeS002G019082F00LogH4 := by
  have hBridge1 : q11EdgeS002G019082F00LogY = N3.frac (53780387025) (2252803642577) := rfl
  have hInt2 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53780387025 : Int) * (53780387025 : Int) * (5075124252008199567200929 : Int) = (2892330028558788350625 : Int) * 2252803642577 * 2252803642577 := rfl
  have hBridge6 : (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) = N3.frac (2892330028558788350625) (5075124252008199567200929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F00LogY ^ 2) = (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) := pow_two q11EdgeS002G019082F00LogY
  have hBridge8 : (q11EdgeS002G019082F00LogY ^ 2) = N3.frac (2892330028558788350625) (5075124252008199567200929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F00LogH4 = N3.frac (55852397742347224334365844) (502437300948811757152891971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55826366772090195239210219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2892330028558788350625 : Int) * (1 : Int) * (55826366772090195239210219 : Int) = (2892330028558788350625 : Int) * 5075124252008199567200929 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G019082F00LogY ^ 2) * q11EdgeS002G019082F00LogH5) = N3.frac (2892330028558788350625) (55826366772090195239210219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55826366772090195239210219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (502437300948811757152891971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55826366772090195239210219 + (2892330028558788350625 : Int) * 9) * (502437300948811757152891971 : Int) = (55852397742347224334365844 : Int) * 9 * 55826366772090195239210219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082F00LogY ^ 2) * q11EdgeS002G019082F00LogH5)) = N3.frac (55852397742347224334365844) (502437300948811757152891971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (502437300948811757152891971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (502437300948811757152891971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55852397742347224334365844 : Int) * 502437300948811757152891971 = (55852397742347224334365844 : Int) * 502437300948811757152891971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082F00LogY ^ 2) * q11EdgeS002G019082F00LogH5)) = q11EdgeS002G019082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F00LogY ^ 2) 4 1 q11EdgeS002G019082F00LogH5 q11EdgeS002G019082F00LogH4 q11EdgeS002G019082F00LogH5_exact hBridge32
theorem q11EdgeS002G019082F00LogH3_exact : hsum (q11EdgeS002G019082F00LogY ^ 2) 3 3 = q11EdgeS002G019082F00LogH3 := by
  have hBridge1 : q11EdgeS002G019082F00LogY = N3.frac (53780387025) (2252803642577) := rfl
  have hInt2 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53780387025 : Int) * (53780387025 : Int) * (5075124252008199567200929 : Int) = (2892330028558788350625 : Int) * 2252803642577 * 2252803642577 := rfl
  have hBridge6 : (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) = N3.frac (2892330028558788350625) (5075124252008199567200929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F00LogY ^ 2) = (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) := pow_two q11EdgeS002G019082F00LogY
  have hBridge8 : (q11EdgeS002G019082F00LogY ^ 2) = N3.frac (2892330028558788350625) (5075124252008199567200929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F00LogH3 = N3.frac (283451392903217480821807015358741292445696517800951) (1983280235345777610451035309757312388398961101654157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F00LogH4 = N3.frac (55852397742347224334365844) (502437300948811757152891971) := rfl
  have hInt19 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502437300948811757152891971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (283325747906539658635862187108187484056994443093451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2892330028558788350625 : Int) * (55852397742347224334365844 : Int) * (283325747906539658635862187108187484056994443093451 : Int) = (17949285239688883706404035793401198386010672500 : Int) * 5075124252008199567200929 * 502437300948811757152891971 := rfl
  have hBridge23 : ((q11EdgeS002G019082F00LogY ^ 2) * q11EdgeS002G019082F00LogH4) = N3.frac (17949285239688883706404035793401198386010672500) (283325747906539658635862187108187484056994443093451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (283325747906539658635862187108187484056994443093451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1983280235345777610451035309757312388398961101654157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 283325747906539658635862187108187484056994443093451 + (17949285239688883706404035793401198386010672500 : Int) * 7) * (1983280235345777610451035309757312388398961101654157 : Int) = (283451392903217480821807015358741292445696517800951 : Int) * 7 * 283325747906539658635862187108187484056994443093451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082F00LogY ^ 2) * q11EdgeS002G019082F00LogH4)) = N3.frac (283451392903217480821807015358741292445696517800951) (1983280235345777610451035309757312388398961101654157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1983280235345777610451035309757312388398961101654157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1983280235345777610451035309757312388398961101654157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283451392903217480821807015358741292445696517800951 : Int) * 1983280235345777610451035309757312388398961101654157 = (283451392903217480821807015358741292445696517800951 : Int) * 1983280235345777610451035309757312388398961101654157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082F00LogY ^ 2) * q11EdgeS002G019082F00LogH4)) = q11EdgeS002G019082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F00LogY ^ 2) 3 2 q11EdgeS002G019082F00LogH4 q11EdgeS002G019082F00LogH3 q11EdgeS002G019082F00LogH4_exact hBridge32
theorem q11EdgeS002G019082F00LogH2_exact : hsum (q11EdgeS002G019082F00LogY ^ 2) 2 4 = q11EdgeS002G019082F00LogH2 := by
  have hBridge1 : q11EdgeS002G019082F00LogY = N3.frac (53780387025) (2252803642577) := rfl
  have hInt2 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53780387025 : Int) * (53780387025 : Int) * (5075124252008199567200929 : Int) = (2892330028558788350625 : Int) * 2252803642577 * 2252803642577 := rfl
  have hBridge6 : (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) = N3.frac (2892330028558788350625) (5075124252008199567200929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F00LogY ^ 2) = (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) := pow_two q11EdgeS002G019082F00LogY
  have hBridge8 : (q11EdgeS002G019082F00LogY ^ 2) = N3.frac (2892330028558788350625) (5075124252008199567200929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F00LogH2 = N3.frac (10069492795808539552936240816519989399155990762468946525656675563151019333728) (50326968104659427980833249725747266252178239245162419162437929631721435559265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F00LogH3 = N3.frac (283451392903217480821807015358741292445696517800951) (1983280235345777610451035309757312388398961101654157) := rfl
  have hInt19 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1983280235345777610451035309757312388398961101654157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10065393620931885596166649945149453250435647849032483832487585926344287111853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2892330028558788350625 : Int) * (283451392903217480821807015358741292445696517800951 : Int) * (10065393620931885596166649945149453250435647849032483832487585926344287111853 : Int) = (819834975330791353918174274107229744068582687292538633817927361346444375 : Int) * 5075124252008199567200929 * 1983280235345777610451035309757312388398961101654157 := rfl
  have hBridge23 : ((q11EdgeS002G019082F00LogY ^ 2) * q11EdgeS002G019082F00LogH3) = N3.frac (819834975330791353918174274107229744068582687292538633817927361346444375) (10065393620931885596166649945149453250435647849032483832487585926344287111853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10065393620931885596166649945149453250435647849032483832487585926344287111853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50326968104659427980833249725747266252178239245162419162437929631721435559265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10065393620931885596166649945149453250435647849032483832487585926344287111853 + (819834975330791353918174274107229744068582687292538633817927361346444375 : Int) * 5) * (50326968104659427980833249725747266252178239245162419162437929631721435559265 : Int) = (10069492795808539552936240816519989399155990762468946525656675563151019333728 : Int) * 5 * 10065393620931885596166649945149453250435647849032483832487585926344287111853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082F00LogY ^ 2) * q11EdgeS002G019082F00LogH3)) = N3.frac (10069492795808539552936240816519989399155990762468946525656675563151019333728) (50326968104659427980833249725747266252178239245162419162437929631721435559265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50326968104659427980833249725747266252178239245162419162437929631721435559265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50326968104659427980833249725747266252178239245162419162437929631721435559265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10069492795808539552936240816519989399155990762468946525656675563151019333728 : Int) * 50326968104659427980833249725747266252178239245162419162437929631721435559265 = (10069492795808539552936240816519989399155990762468946525656675563151019333728 : Int) * 50326968104659427980833249725747266252178239245162419162437929631721435559265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082F00LogY ^ 2) * q11EdgeS002G019082F00LogH3)) = q11EdgeS002G019082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F00LogY ^ 2) 2 3 q11EdgeS002G019082F00LogH3 q11EdgeS002G019082F00LogH2 q11EdgeS002G019082F00LogH3_exact hBridge32
theorem q11EdgeS002G019082F00LogH1_exact : hsum (q11EdgeS002G019082F00LogY ^ 2) 1 5 = q11EdgeS002G019082F00LogH1 := by
  have hBridge1 : q11EdgeS002G019082F00LogY = N3.frac (53780387025) (2252803642577) := rfl
  have hInt2 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53780387025 : Int) * (53780387025 : Int) * (5075124252008199567200929 : Int) = (2892330028558788350625 : Int) * 2252803642577 * 2252803642577 := rfl
  have hBridge6 : (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) = N3.frac (2892330028558788350625) (5075124252008199567200929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F00LogY ^ 2) = (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) := pow_two q11EdgeS002G019082F00LogY
  have hBridge8 : (q11EdgeS002G019082F00LogY ^ 2) = N3.frac (2892330028558788350625) (5075124252008199567200929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F00LogH1 = N3.frac (51100597849431443356648746458632667378578996972565888646118343347102009017365834528014705646079939437) (153249369814800117901780429330394358558507462113176928399816954540228771713396236476373919298245534311) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F00LogH2 = N3.frac (10069492795808539552936240816519989399155990762468946525656675563151019333728) (50326968104659427980833249725747266252178239245162419162437929631721435559265) := rfl
  have hInt19 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50326968104659427980833249725747266252178239245162419162437929631721435559265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51083123271600039300593476443464786186169154037725642799938984846742923904465412158791306432748511437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2892330028558788350625 : Int) * (10069492795808539552936240816519989399155990762468946525656675563151019333728 : Int) * (51083123271600039300593476443464786186169154037725642799938984846742923904465412158791306432748511437 : Int) = (5824859277134685351756671722627064136614311613415282059786166786361704300140789741133071110476000 : Int) * 5075124252008199567200929 * 50326968104659427980833249725747266252178239245162419162437929631721435559265 := rfl
  have hBridge23 : ((q11EdgeS002G019082F00LogY ^ 2) * q11EdgeS002G019082F00LogH2) = N3.frac (5824859277134685351756671722627064136614311613415282059786166786361704300140789741133071110476000) (51083123271600039300593476443464786186169154037725642799938984846742923904465412158791306432748511437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51083123271600039300593476443464786186169154037725642799938984846742923904465412158791306432748511437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (153249369814800117901780429330394358558507462113176928399816954540228771713396236476373919298245534311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51083123271600039300593476443464786186169154037725642799938984846742923904465412158791306432748511437 + (5824859277134685351756671722627064136614311613415282059786166786361704300140789741133071110476000 : Int) * 3) * (153249369814800117901780429330394358558507462113176928399816954540228771713396236476373919298245534311 : Int) = (51100597849431443356648746458632667378578996972565888646118343347102009017365834528014705646079939437 : Int) * 3 * 51083123271600039300593476443464786186169154037725642799938984846742923904465412158791306432748511437 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082F00LogY ^ 2) * q11EdgeS002G019082F00LogH2)) = N3.frac (51100597849431443356648746458632667378578996972565888646118343347102009017365834528014705646079939437) (153249369814800117901780429330394358558507462113176928399816954540228771713396236476373919298245534311) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153249369814800117901780429330394358558507462113176928399816954540228771713396236476373919298245534311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153249369814800117901780429330394358558507462113176928399816954540228771713396236476373919298245534311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51100597849431443356648746458632667378578996972565888646118343347102009017365834528014705646079939437 : Int) * 153249369814800117901780429330394358558507462113176928399816954540228771713396236476373919298245534311 = (51100597849431443356648746458632667378578996972565888646118343347102009017365834528014705646079939437 : Int) * 153249369814800117901780429330394358558507462113176928399816954540228771713396236476373919298245534311 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082F00LogY ^ 2) * q11EdgeS002G019082F00LogH2)) = q11EdgeS002G019082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F00LogY ^ 2) 1 4 q11EdgeS002G019082F00LogH2 q11EdgeS002G019082F00LogH1 q11EdgeS002G019082F00LogH2_exact hBridge32
theorem q11EdgeS002G019082F00LogH0_exact : hsum (q11EdgeS002G019082F00LogY ^ 2) 0 6 = q11EdgeS002G019082F00LogH0 := by
  have hBridge1 : q11EdgeS002G019082F00LogY = N3.frac (53780387025) (2252803642577) := rfl
  have hInt2 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53780387025 : Int) * (53780387025 : Int) * (5075124252008199567200929 : Int) = (2892330028558788350625 : Int) * 2252803642577 * 2252803642577 := rfl
  have hBridge6 : (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) = N3.frac (2892330028558788350625) (5075124252008199567200929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F00LogY ^ 2) = (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) := pow_two q11EdgeS002G019082F00LogY
  have hBridge8 : (q11EdgeS002G019082F00LogY ^ 2) = N3.frac (2892330028558788350625) (5075124252008199567200929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082F00LogH0 = N3.frac (259302464381900874202405912053558729191359016230938601775764039773832905651537250814912240277659156887266625747433973807224348) (259253197784021801800693894886506016927911718485968237171725960003367859301254737964859208986984532166584700947903673433524973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082F00LogH1 = N3.frac (51100597849431443356648746458632667378578996972565888646118343347102009017365834528014705646079939437) (153249369814800117901780429330394358558507462113176928399816954540228771713396236476373919298245534311) := rfl
  have hInt19 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153249369814800117901780429330394358558507462113176928399816954540228771713396236476373919298245534311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259253197784021801800693894886506016927911718485968237171725960003367859301254737964859208986984532166584700947903673433524973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2892330028558788350625 : Int) * (51100597849431443356648746458632667378578996972565888646118343347102009017365834528014705646079939437 : Int) * (259253197784021801800693894886506016927911718485968237171725960003367859301254737964859208986984532166584700947903673433524973 : Int) = (49266597879072401712017167052712263447297744970364604038079770465046350282512850053031290674624720681924799530300373699375 : Int) * 5075124252008199567200929 * 153249369814800117901780429330394358558507462113176928399816954540228771713396236476373919298245534311 := rfl
  have hBridge23 : ((q11EdgeS002G019082F00LogY ^ 2) * q11EdgeS002G019082F00LogH1) = N3.frac (49266597879072401712017167052712263447297744970364604038079770465046350282512850053031290674624720681924799530300373699375) (259253197784021801800693894886506016927911718485968237171725960003367859301254737964859208986984532166584700947903673433524973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (259253197784021801800693894886506016927911718485968237171725960003367859301254737964859208986984532166584700947903673433524973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (259253197784021801800693894886506016927911718485968237171725960003367859301254737964859208986984532166584700947903673433524973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 259253197784021801800693894886506016927911718485968237171725960003367859301254737964859208986984532166584700947903673433524973 + (49266597879072401712017167052712263447297744970364604038079770465046350282512850053031290674624720681924799530300373699375 : Int) * 1) * (259253197784021801800693894886506016927911718485968237171725960003367859301254737964859208986984532166584700947903673433524973 : Int) = (259302464381900874202405912053558729191359016230938601775764039773832905651537250814912240277659156887266625747433973807224348 : Int) * 1 * 259253197784021801800693894886506016927911718485968237171725960003367859301254737964859208986984532166584700947903673433524973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082F00LogY ^ 2) * q11EdgeS002G019082F00LogH1)) = N3.frac (259302464381900874202405912053558729191359016230938601775764039773832905651537250814912240277659156887266625747433973807224348) (259253197784021801800693894886506016927911718485968237171725960003367859301254737964859208986984532166584700947903673433524973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259253197784021801800693894886506016927911718485968237171725960003367859301254737964859208986984532166584700947903673433524973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (259253197784021801800693894886506016927911718485968237171725960003367859301254737964859208986984532166584700947903673433524973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (259302464381900874202405912053558729191359016230938601775764039773832905651537250814912240277659156887266625747433973807224348 : Int) * 259253197784021801800693894886506016927911718485968237171725960003367859301254737964859208986984532166584700947903673433524973 = (259302464381900874202405912053558729191359016230938601775764039773832905651537250814912240277659156887266625747433973807224348 : Int) * 259253197784021801800693894886506016927911718485968237171725960003367859301254737964859208986984532166584700947903673433524973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082F00LogY ^ 2) * q11EdgeS002G019082F00LogH1)) = q11EdgeS002G019082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082F00LogY ^ 2) 0 5 q11EdgeS002G019082F00LogH1 q11EdgeS002G019082F00LogH0 q11EdgeS002G019082F00LogH1_exact hBridge32
theorem q11EdgeS002G019082F00LogP0_exact : (q11EdgeS002G019082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G019082F00LogP0 := by
  have hBridge1 : q11EdgeS002G019082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G019082F00LogP1_exact : (q11EdgeS002G019082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G019082F00LogP1 := by
  have hBridge1 : q11EdgeS002G019082F00LogP1 = N3.frac (2892330028558788350625) (5075124252008199567200929) := rfl
  have hBridge2 : q11EdgeS002G019082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082F00LogY = N3.frac (53780387025) (2252803642577) := rfl
  have hInt4 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53780387025 : Int) * (53780387025 : Int) * (5075124252008199567200929 : Int) = (2892330028558788350625 : Int) * 2252803642577 * 2252803642577 := rfl
  have hBridge8 : (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) = N3.frac (2892330028558788350625) (5075124252008199567200929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F00LogY ^ 2) = (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) := pow_two q11EdgeS002G019082F00LogY
  have hBridge10 : (q11EdgeS002G019082F00LogY ^ 2) = N3.frac (2892330028558788350625) (5075124252008199567200929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2892330028558788350625 : Int) * (5075124252008199567200929 : Int) = (2892330028558788350625 : Int) * 1 * 5075124252008199567200929 := rfl
  have hBridge15 : (q11EdgeS002G019082F00LogP0 * (q11EdgeS002G019082F00LogY ^ 2)) = N3.frac (2892330028558788350625) (5075124252008199567200929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2892330028558788350625 : Int) * 5075124252008199567200929 = (2892330028558788350625 : Int) * 5075124252008199567200929 := rfl
  have hBridge19 : (q11EdgeS002G019082F00LogP0 * (q11EdgeS002G019082F00LogY ^ 2)) = q11EdgeS002G019082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F00LogY ^ 2) 0 q11EdgeS002G019082F00LogP0 q11EdgeS002G019082F00LogP1 q11EdgeS002G019082F00LogP0_exact hBridge19
theorem q11EdgeS002G019082F00LogP2_exact : (q11EdgeS002G019082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G019082F00LogP2 := by
  have hBridge1 : q11EdgeS002G019082F00LogP2 = N3.frac (8365572994102881435930804555794207937890625) (25756886173321787148714744282562498550635858463041) := rfl
  have hBridge2 : q11EdgeS002G019082F00LogP1 = N3.frac (2892330028558788350625) (5075124252008199567200929) := rfl
  have hBridge3 : q11EdgeS002G019082F00LogY = N3.frac (53780387025) (2252803642577) := rfl
  have hInt4 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53780387025 : Int) * (53780387025 : Int) * (5075124252008199567200929 : Int) = (2892330028558788350625 : Int) * 2252803642577 * 2252803642577 := rfl
  have hBridge8 : (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) = N3.frac (2892330028558788350625) (5075124252008199567200929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F00LogY ^ 2) = (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) := pow_two q11EdgeS002G019082F00LogY
  have hBridge10 : (q11EdgeS002G019082F00LogY ^ 2) = N3.frac (2892330028558788350625) (5075124252008199567200929) := hBridge9.trans hBridge8
  have hInt11 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25756886173321787148714744282562498550635858463041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2892330028558788350625 : Int) * (2892330028558788350625 : Int) * (25756886173321787148714744282562498550635858463041 : Int) = (8365572994102881435930804555794207937890625 : Int) * 5075124252008199567200929 * 5075124252008199567200929 := rfl
  have hBridge15 : (q11EdgeS002G019082F00LogP1 * (q11EdgeS002G019082F00LogY ^ 2)) = N3.frac (8365572994102881435930804555794207937890625) (25756886173321787148714744282562498550635858463041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25756886173321787148714744282562498550635858463041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25756886173321787148714744282562498550635858463041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8365572994102881435930804555794207937890625 : Int) * 25756886173321787148714744282562498550635858463041 = (8365572994102881435930804555794207937890625 : Int) * 25756886173321787148714744282562498550635858463041 := rfl
  have hBridge19 : (q11EdgeS002G019082F00LogP1 * (q11EdgeS002G019082F00LogY ^ 2)) = q11EdgeS002G019082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F00LogY ^ 2) 1 q11EdgeS002G019082F00LogP1 q11EdgeS002G019082F00LogP2 q11EdgeS002G019082F00LogP1_exact hBridge19
theorem q11EdgeS002G019082F00LogP3_exact : (q11EdgeS002G019082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G019082F00LogP3 := by
  have hBridge1 : q11EdgeS002G019082F00LogP3 = N3.frac (24195997976944215633874216116066494896598494907729684785400390625) (130719397674440072677488960326616275979683738299123166655682934108367365089) := rfl
  have hBridge2 : q11EdgeS002G019082F00LogP2 = N3.frac (8365572994102881435930804555794207937890625) (25756886173321787148714744282562498550635858463041) := rfl
  have hBridge3 : q11EdgeS002G019082F00LogY = N3.frac (53780387025) (2252803642577) := rfl
  have hInt4 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53780387025 : Int) * (53780387025 : Int) * (5075124252008199567200929 : Int) = (2892330028558788350625 : Int) * 2252803642577 * 2252803642577 := rfl
  have hBridge8 : (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) = N3.frac (2892330028558788350625) (5075124252008199567200929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F00LogY ^ 2) = (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) := pow_two q11EdgeS002G019082F00LogY
  have hBridge10 : (q11EdgeS002G019082F00LogY ^ 2) = N3.frac (2892330028558788350625) (5075124252008199567200929) := hBridge9.trans hBridge8
  have hInt11 : (25756886173321787148714744282562498550635858463041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (130719397674440072677488960326616275979683738299123166655682934108367365089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8365572994102881435930804555794207937890625 : Int) * (2892330028558788350625 : Int) * (130719397674440072677488960326616275979683738299123166655682934108367365089 : Int) = (24195997976944215633874216116066494896598494907729684785400390625 : Int) * 25756886173321787148714744282562498550635858463041 * 5075124252008199567200929 := rfl
  have hBridge15 : (q11EdgeS002G019082F00LogP2 * (q11EdgeS002G019082F00LogY ^ 2)) = N3.frac (24195997976944215633874216116066494896598494907729684785400390625) (130719397674440072677488960326616275979683738299123166655682934108367365089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130719397674440072677488960326616275979683738299123166655682934108367365089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130719397674440072677488960326616275979683738299123166655682934108367365089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24195997976944215633874216116066494896598494907729684785400390625 : Int) * 130719397674440072677488960326616275979683738299123166655682934108367365089 = (24195997976944215633874216116066494896598494907729684785400390625 : Int) * 130719397674440072677488960326616275979683738299123166655682934108367365089 := rfl
  have hBridge19 : (q11EdgeS002G019082F00LogP2 * (q11EdgeS002G019082F00LogY ^ 2)) = q11EdgeS002G019082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F00LogY ^ 2) 2 q11EdgeS002G019082F00LogP2 q11EdgeS002G019082F00LogP3 q11EdgeS002G019082F00LogP2_exact hBridge19
theorem q11EdgeS002G019082F00LogP4_exact : (q11EdgeS002G019082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G019082F00LogP4 := by
  have hBridge1 : q11EdgeS002G019082F00LogP4 = N3.frac (69982811519663448360023944279147568536352172127326909504136017932202228857574462890625) (663417185345455055851863330434607612807391610879553802596610192814843167590459898166120862762967681) := rfl
  have hBridge2 : q11EdgeS002G019082F00LogP3 = N3.frac (24195997976944215633874216116066494896598494907729684785400390625) (130719397674440072677488960326616275979683738299123166655682934108367365089) := rfl
  have hBridge3 : q11EdgeS002G019082F00LogY = N3.frac (53780387025) (2252803642577) := rfl
  have hInt4 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53780387025 : Int) * (53780387025 : Int) * (5075124252008199567200929 : Int) = (2892330028558788350625 : Int) * 2252803642577 * 2252803642577 := rfl
  have hBridge8 : (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) = N3.frac (2892330028558788350625) (5075124252008199567200929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F00LogY ^ 2) = (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) := pow_two q11EdgeS002G019082F00LogY
  have hBridge10 : (q11EdgeS002G019082F00LogY ^ 2) = N3.frac (2892330028558788350625) (5075124252008199567200929) := hBridge9.trans hBridge8
  have hInt11 : (130719397674440072677488960326616275979683738299123166655682934108367365089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (663417185345455055851863330434607612807391610879553802596610192814843167590459898166120862762967681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24195997976944215633874216116066494896598494907729684785400390625 : Int) * (2892330028558788350625 : Int) * (663417185345455055851863330434607612807391610879553802596610192814843167590459898166120862762967681 : Int) = (69982811519663448360023944279147568536352172127326909504136017932202228857574462890625 : Int) * 130719397674440072677488960326616275979683738299123166655682934108367365089 * 5075124252008199567200929 := rfl
  have hBridge15 : (q11EdgeS002G019082F00LogP3 * (q11EdgeS002G019082F00LogY ^ 2)) = N3.frac (69982811519663448360023944279147568536352172127326909504136017932202228857574462890625) (663417185345455055851863330434607612807391610879553802596610192814843167590459898166120862762967681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (663417185345455055851863330434607612807391610879553802596610192814843167590459898166120862762967681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (663417185345455055851863330434607612807391610879553802596610192814843167590459898166120862762967681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69982811519663448360023944279147568536352172127326909504136017932202228857574462890625 : Int) * 663417185345455055851863330434607612807391610879553802596610192814843167590459898166120862762967681 = (69982811519663448360023944279147568536352172127326909504136017932202228857574462890625 : Int) * 663417185345455055851863330434607612807391610879553802596610192814843167590459898166120862762967681 := rfl
  have hBridge19 : (q11EdgeS002G019082F00LogP3 * (q11EdgeS002G019082F00LogY ^ 2)) = q11EdgeS002G019082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F00LogY ^ 2) 3 q11EdgeS002G019082F00LogP3 q11EdgeS002G019082F00LogP4 q11EdgeS002G019082F00LogP3_exact hBridge19
theorem q11EdgeS002G019082F00LogP5_exact : (q11EdgeS002G019082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G019082F00LogP5 := by
  have hBridge1 : q11EdgeS002G019082F00LogP5 = N3.frac (202413387241292483966897596901774967730131171430299635348416296113649776769281460801799179344272613525390625) (3366924646545737685723297336188389830232619720596990093139298181861920250665645947595574142688110807358242869453294460175649) := rfl
  have hBridge2 : q11EdgeS002G019082F00LogP4 = N3.frac (69982811519663448360023944279147568536352172127326909504136017932202228857574462890625) (663417185345455055851863330434607612807391610879553802596610192814843167590459898166120862762967681) := rfl
  have hBridge3 : q11EdgeS002G019082F00LogY = N3.frac (53780387025) (2252803642577) := rfl
  have hInt4 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53780387025 : Int) * (53780387025 : Int) * (5075124252008199567200929 : Int) = (2892330028558788350625 : Int) * 2252803642577 * 2252803642577 := rfl
  have hBridge8 : (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) = N3.frac (2892330028558788350625) (5075124252008199567200929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F00LogY ^ 2) = (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) := pow_two q11EdgeS002G019082F00LogY
  have hBridge10 : (q11EdgeS002G019082F00LogY ^ 2) = N3.frac (2892330028558788350625) (5075124252008199567200929) := hBridge9.trans hBridge8
  have hInt11 : (663417185345455055851863330434607612807391610879553802596610192814843167590459898166120862762967681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3366924646545737685723297336188389830232619720596990093139298181861920250665645947595574142688110807358242869453294460175649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69982811519663448360023944279147568536352172127326909504136017932202228857574462890625 : Int) * (2892330028558788350625 : Int) * (3366924646545737685723297336188389830232619720596990093139298181861920250665645947595574142688110807358242869453294460175649 : Int) = (202413387241292483966897596901774967730131171430299635348416296113649776769281460801799179344272613525390625 : Int) * 663417185345455055851863330434607612807391610879553802596610192814843167590459898166120862762967681 * 5075124252008199567200929 := rfl
  have hBridge15 : (q11EdgeS002G019082F00LogP4 * (q11EdgeS002G019082F00LogY ^ 2)) = N3.frac (202413387241292483966897596901774967730131171430299635348416296113649776769281460801799179344272613525390625) (3366924646545737685723297336188389830232619720596990093139298181861920250665645947595574142688110807358242869453294460175649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3366924646545737685723297336188389830232619720596990093139298181861920250665645947595574142688110807358242869453294460175649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3366924646545737685723297336188389830232619720596990093139298181861920250665645947595574142688110807358242869453294460175649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202413387241292483966897596901774967730131171430299635348416296113649776769281460801799179344272613525390625 : Int) * 3366924646545737685723297336188389830232619720596990093139298181861920250665645947595574142688110807358242869453294460175649 = (202413387241292483966897596901774967730131171430299635348416296113649776769281460801799179344272613525390625 : Int) * 3366924646545737685723297336188389830232619720596990093139298181861920250665645947595574142688110807358242869453294460175649 := rfl
  have hBridge19 : (q11EdgeS002G019082F00LogP4 * (q11EdgeS002G019082F00LogY ^ 2)) = q11EdgeS002G019082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F00LogY ^ 2) 4 q11EdgeS002G019082F00LogP4 q11EdgeS002G019082F00LogP5 q11EdgeS002G019082F00LogP4_exact hBridge19
theorem q11EdgeS002G019082F00LogP6_exact : (q11EdgeS002G019082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G019082F00LogP6 := by
  have hBridge1 : q11EdgeS002G019082F00LogP6 = N3.frac (585446318100288575709147723529115470935608331859503941754110950879929439336507553370554951491024983375790907869398593902587890625) (17087560928368408680944476369320996115667425782993356311078357365133802517642679936115142952012125604177988280453022117956723342552868068332615977921) := rfl
  have hBridge2 : q11EdgeS002G019082F00LogP5 = N3.frac (202413387241292483966897596901774967730131171430299635348416296113649776769281460801799179344272613525390625) (3366924646545737685723297336188389830232619720596990093139298181861920250665645947595574142688110807358242869453294460175649) := rfl
  have hBridge3 : q11EdgeS002G019082F00LogY = N3.frac (53780387025) (2252803642577) := rfl
  have hInt4 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53780387025 : Int) * (53780387025 : Int) * (5075124252008199567200929 : Int) = (2892330028558788350625 : Int) * 2252803642577 * 2252803642577 := rfl
  have hBridge8 : (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) = N3.frac (2892330028558788350625) (5075124252008199567200929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F00LogY ^ 2) = (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) := pow_two q11EdgeS002G019082F00LogY
  have hBridge10 : (q11EdgeS002G019082F00LogY ^ 2) = N3.frac (2892330028558788350625) (5075124252008199567200929) := hBridge9.trans hBridge8
  have hInt11 : (3366924646545737685723297336188389830232619720596990093139298181861920250665645947595574142688110807358242869453294460175649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17087560928368408680944476369320996115667425782993356311078357365133802517642679936115142952012125604177988280453022117956723342552868068332615977921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202413387241292483966897596901774967730131171430299635348416296113649776769281460801799179344272613525390625 : Int) * (2892330028558788350625 : Int) * (17087560928368408680944476369320996115667425782993356311078357365133802517642679936115142952012125604177988280453022117956723342552868068332615977921 : Int) = (585446318100288575709147723529115470935608331859503941754110950879929439336507553370554951491024983375790907869398593902587890625 : Int) * 3366924646545737685723297336188389830232619720596990093139298181861920250665645947595574142688110807358242869453294460175649 * 5075124252008199567200929 := rfl
  have hBridge15 : (q11EdgeS002G019082F00LogP5 * (q11EdgeS002G019082F00LogY ^ 2)) = N3.frac (585446318100288575709147723529115470935608331859503941754110950879929439336507553370554951491024983375790907869398593902587890625) (17087560928368408680944476369320996115667425782993356311078357365133802517642679936115142952012125604177988280453022117956723342552868068332615977921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17087560928368408680944476369320996115667425782993356311078357365133802517642679936115142952012125604177988280453022117956723342552868068332615977921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17087560928368408680944476369320996115667425782993356311078357365133802517642679936115142952012125604177988280453022117956723342552868068332615977921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (585446318100288575709147723529115470935608331859503941754110950879929439336507553370554951491024983375790907869398593902587890625 : Int) * 17087560928368408680944476369320996115667425782993356311078357365133802517642679936115142952012125604177988280453022117956723342552868068332615977921 = (585446318100288575709147723529115470935608331859503941754110950879929439336507553370554951491024983375790907869398593902587890625 : Int) * 17087560928368408680944476369320996115667425782993356311078357365133802517642679936115142952012125604177988280453022117956723342552868068332615977921 := rfl
  have hBridge19 : (q11EdgeS002G019082F00LogP5 * (q11EdgeS002G019082F00LogY ^ 2)) = q11EdgeS002G019082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F00LogY ^ 2) 5 q11EdgeS002G019082F00LogP5 q11EdgeS002G019082F00LogP6 q11EdgeS002G019082F00LogP5_exact hBridge19
def q11EdgeS002G019082F00LogPositive : QI := ⟨((2338876637221 : Rat) / 1099511627776), ((2338876637223 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082F00LogPositive_exact : logPos q11EdgeS002G019082F00LogArgument q11EdgeS002G019082F00LogK = q11EdgeS002G019082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G019082F00LogArgument q11EdgeS002G019082F00LogK q11EdgeS002G019082F00LogDown q11EdgeS002G019082F00LogUp q11EdgeS002G019082F00LogY q11EdgeS002G019082F00LogH0 q11EdgeS002G019082F00LogP6 q11EdgeS002G019082F00LogPositive
    q11EdgeS002G019082F00LogDown_exact q11EdgeS002G019082F00LogUp_exact q11EdgeS002G019082F00LogY_exact q11EdgeS002G019082F00LogH0_exact q11EdgeS002G019082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F00LogDown = N3.frac (1153292014801) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082F00LogUp = N3.frac (576646007401) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G019082F00LogY = N3.frac (53780387025) (2252803642577) := rfl
  have hBridge7 : q11EdgeS002G019082F00LogH0 = N3.frac (259302464381900874202405912053558729191359016230938601775764039773832905651537250814912240277659156887266625747433973807224348) (259253197784021801800693894886506016927911718485968237171725960003367859301254737964859208986984532166584700947903673433524973) := rfl
  have hBridge8 : q11EdgeS002G019082F00LogP6 = N3.frac (585446318100288575709147723529115470935608331859503941754110950879929439336507553370554951491024983375790907869398593902587890625) (17087560928368408680944476369320996115667425782993356311078357365133802517642679936115142952012125604177988280453022117956723342552868068332615977921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1153292014801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1153292014800 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G019082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2252803642577 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2252803642576 rfl
  have hInt15 : (0 : Int) * 2252803642577 ≤ (53780387025 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53780387025 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G019082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (259253197784021801800693894886506016927911718485968237171725960003367859301254737964859208986984532166584700947903673433524973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (584046548317579739625385944166486308939627142627073032163187694969619324621553503673814477828841648248038240057037620223164123643495575421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53780387025 : Int) * (259302464381900874202405912053558729191359016230938601775764039773832905651537250814912240277659156887266625747433973807224348 : Int) * (584046548317579739625385944166486308939627142627073032163187694969619324621553503673814477828841648248038240057037620223164123643495575421 : Int) = (13945386890994906419791228136388500984478453178623134782512942324114227133619983135030476923542302918432393427062829011986238176443284700 : Int) * 2252803642577 * 259253197784021801800693894886506016927911718485968237171725960003367859301254737964859208986984532166584700947903673433524973 := rfl
  have hBridge21 : (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogH0) = N3.frac (13945386890994906419791228136388500984478453178623134782512942324114227133619983135030476923542302918432393427062829011986238176443284700) (584046548317579739625385944166486308939627142627073032163187694969619324621553503673814477828841648248038240057037620223164123643495575421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (584046548317579739625385944166486308939627142627073032163187694969619324621553503673814477828841648248038240057037620223164123643495575421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (584046548317579739625385944166486308939627142627073032163187694969619324621553503673814477828841648248038240057037620223164123643495575421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (13945386890994906419791228136388500984478453178623134782512942324114227133619983135030476923542302918432393427062829011986238176443284700 : Int) * (584046548317579739625385944166486308939627142627073032163187694969619324621553503673814477828841648248038240057037620223164123643495575421 : Int) = (27890773781989812839582456272777001968956906357246269565025884648228454267239966270060953847084605836864786854125658023972476352886569400 : Int) * 1 * 584046548317579739625385944166486308939627142627073032163187694969619324621553503673814477828841648248038240057037620223164123643495575421 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogH0)) = N3.frac (27890773781989812839582456272777001968956906357246269565025884648228454267239966270060953847084605836864786854125658023972476352886569400) (584046548317579739625385944166486308939627142627073032163187694969619324621553503673814477828841648248038240057037620223164123643495575421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17087560928368408680944476369320996115667425782993356311078357365133802517642679936115142952012125604177988280453022117956723342552868068332615977921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38494919502184774849844704173494239981541644823432239436188175011043166328736402667400347696781985272564618888048584875060853706550544130538227017875739807542417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53780387025 : Int) * (585446318100288575709147723529115470935608331859503941754110950879929439336507553370554951491024983375790907869398593902587890625 : Int) * (38494919502184774849844704173494239981541644823432239436188175011043166328736402667400347696781985272564618888048584875060853706550544130538227017875739807542417 : Int) = (31485529569794782365823978404293528882832154941218759912049144323113369552208635432104288530217424419894226040692374534071981906890869140625 : Int) * 2252803642577 * 17087560928368408680944476369320996115667425782993356311078357365133802517642679936115142952012125604177988280453022117956723342552868068332615977921 := rfl
  have hBridge31 : (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogP6) = N3.frac (31485529569794782365823978404293528882832154941218759912049144323113369552208635432104288530217424419894226040692374534071981906890869140625) (38494919502184774849844704173494239981541644823432239436188175011043166328736402667400347696781985272564618888048584875060853706550544130538227017875739807542417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2252803642577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (53780387025 : Int) * (53780387025 : Int) * (5075124252008199567200929 : Int) = (2892330028558788350625 : Int) * 2252803642577 * 2252803642577 := rfl
  have hBridge36 : (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) = N3.frac (2892330028558788350625) (5075124252008199567200929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G019082F00LogY ^ 2) = (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogY) := pow_two q11EdgeS002G019082F00LogY
  have hBridge38 : (q11EdgeS002G019082F00LogY ^ 2) = N3.frac (2892330028558788350625) (5075124252008199567200929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5075124252008199567200929 - (2892330028558788350625 : Int) * 1) * (5075124252008199567200929 : Int) = (5072231921979640778850304 : Int) * 1 * 5075124252008199567200929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G019082F00LogY ^ 2)) = N3.frac (5072231921979640778850304) (5075124252008199567200929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38494919502184774849844704173494239981541644823432239436188175011043166328736402667400347696781985272564618888048584875060853706550544130538227017875739807542417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5075124252008199567200929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38472981120759124886615801186626719901675192646176159688390698889803236202135800483938350472546029693165228775717570978297859972606200441645438452942142588321792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5072231921979640778850304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (31485529569794782365823978404293528882832154941218759912049144323113369552208635432104288530217424419894226040692374534071981906890869140625 : Int) * 5075124252008199567200929 * (38472981120759124886615801186626719901675192646176159688390698889803236202135800483938350472546029693165228775717570978297859972606200441645438452942142588321792 : Int) = (31485529569794782365823978404293528882832154941218759912049144323113369552208635432104288530217424419894226040692374534071981906890869140625 : Int) * 38494919502184774849844704173494239981541644823432239436188175011043166328736402667400347696781985272564618888048584875060853706550544130538227017875739807542417 * (5072231921979640778850304 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogP6) / ((1 : Rat) - (q11EdgeS002G019082F00LogY ^ 2))) = N3.frac (31485529569794782365823978404293528882832154941218759912049144323113369552208635432104288530217424419894226040692374534071981906890869140625) (38472981120759124886615801186626719901675192646176159688390698889803236202135800483938350472546029693165228775717570978297859972606200441645438452942142588321792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38472981120759124886615801186626719901675192646176159688390698889803236202135800483938350472546029693165228775717570978297859972606200441645438452942142588321792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19236490560379562443307900593313359950837596323088079844195349444901618101067900241969175236273014846582614387858785489148929986303100220822719226471071294160896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (31485529569794782365823978404293528882832154941218759912049144323113369552208635432104288530217424419894226040692374534071981906890869140625 : Int) * (19236490560379562443307900593313359950837596323088079844195349444901618101067900241969175236273014846582614387858785489148929986303100220822719226471071294160896 : Int) = (31485529569794782365823978404293528882832154941218759912049144323113369552208635432104288530217424419894226040692374534071981906890869140625 : Int) * 1 * 38472981120759124886615801186626719901675192646176159688390698889803236202135800483938350472546029693165228775717570978297859972606200441645438452942142588321792 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogP6) / ((1 : Rat) - (q11EdgeS002G019082F00LogY ^ 2)))) = N3.frac (31485529569794782365823978404293528882832154941218759912049144323113369552208635432104288530217424419894226040692374534071981906890869140625) (19236490560379562443307900593313359950837596323088079844195349444901618101067900241969175236273014846582614387858785489148929986303100220822719226471071294160896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G019082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G019082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G019082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G019082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((576646007401 : Int) * 1099511627776 - (1153292014801 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G019082F00LogUp - q11EdgeS002G019082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1153292014801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1153292014801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1153292014801 : Int) = (1 : Int) * 1099511627776 * (1153292014801 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G019082F00LogUp - q11EdgeS002G019082F00LogDown) / q11EdgeS002G019082F00LogDown) = N3.frac (1) (1153292014801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (584046548317579739625385944166486308939627142627073032163187694969619324621553503673814477828841648248038240057037620223164123643495575421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19236490560379562443307900593313359950837596323088079844195349444901618101067900241969175236273014846582614387858785489148929986303100220822719226471071294160896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1481209773149226308134708345685128716214494916877782148003041907257424593782228318631626493193022143186861307865126482664467608945338717003349380438272489650388992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((27890773781989812839582456272777001968956906357246269565025884648228454267239966270060953847084605836864786854125658023972476352886569400 : Int) * 19236490560379562443307900593313359950837596323088079844195349444901618101067900241969175236273014846582614387858785489148929986303100220822719226471071294160896 - (31485529569794782365823978404293528882832154941218759912049144323113369552208635432104288530217424419894226040692374534071981906890869140625 : Int) * 584046548317579739625385944166486308939627142627073032163187694969619324621553503673814477828841648248038240057037620223164123643495575421) * (1481209773149226308134708345685128716214494916877782148003041907257424593782228318631626493193022143186861307865126482664467608945338717003349380438272489650388992 : Int) = (70734236552860781463711577306390904346124371076157503086218370100266072015738101168115322927298821935191197801272419684874287414919547514979513055935330429720675 : Int) * 584046548317579739625385944166486308939627142627073032163187694969619324621553503673814477828841648248038240057037620223164123643495575421 * 19236490560379562443307900593313359950837596323088079844195349444901618101067900241969175236273014846582614387858785489148929986303100220822719226471071294160896 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogP6) / ((1 : Rat) - (q11EdgeS002G019082F00LogY ^ 2))))) = N3.frac (70734236552860781463711577306390904346124371076157503086218370100266072015738101168115322927298821935191197801272419684874287414919547514979513055935330429720675) (1481209773149226308134708345685128716214494916877782148003041907257424593782228318631626493193022143186861307865126482664467608945338717003349380438272489650388992) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G019082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1481209773149226308134708345685128716214494916877782148003041907257424593782228318631626493193022143186861307865126482664467608945338717003349380438272489650388992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (706295858931172517840723202555240972621200045050517152787705377224647805110086592975438353153716155618124631817401162464364819023770674230265321940551991296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((70734236552860781463711577306390904346124371076157503086218370100266072015738101168115322927298821935191197801272419684874287414919547514979513055935330429720675 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1481209773149226308134708345685128716214494916877782148003041907257424593782228318631626493193022143186861307865126482664467608945338717003349380438272489650388992) * (706295858931172517840723202555240972621200045050517152787705377224647805110086592975438353153716155618124631817401162464364819023770674230265321940551991296000000000000000000000 : Int) = (1502429662123455037914489621151287490517879218539837278475132951603426367756633127595368157011591717212964472013017533081182836322079215368968996367203404814029136172421294612671 : Int) * 1481209773149226308134708345685128716214494916877782148003041907257424593782228318631626493193022143186861307865126482664467608945338717003349380438272489650388992 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogP6) / ((1 : Rat) - (q11EdgeS002G019082F00LogY ^ 2))))) + ((q11EdgeS002G019082F00LogK : Rat) * L2.lo)) = N3.frac (1502429662123455037914489621151287490517879218539837278475132951603426367756633127595368157011591717212964472013017533081182836322079215368968996367203404814029136172421294612671) (706295858931172517840723202555240972621200045050517152787705377224647805110086592975438353153716155618124631817401162464364819023770674230265321940551991296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (584046548317579739625385944166486308939627142627073032163187694969619324621553503673814477828841648248038240057037620223164123643495575421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19236490560379562443307900593313359950837596323088079844195349444901618101067900241969175236273014846582614387858785489148929986303100220822719226471071294160896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1481209773149226308134708345685128716214494916877782148003041907257424593782228318631626493193022143186861307865126482664467608945338717003349380438272489650388992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((27890773781989812839582456272777001968956906357246269565025884648228454267239966270060953847084605836864786854125658023972476352886569400 : Int) * 19236490560379562443307900593313359950837596323088079844195349444901618101067900241969175236273014846582614387858785489148929986303100220822719226471071294160896 + (31485529569794782365823978404293528882832154941218759912049144323113369552208635432104288530217424419894226040692374534071981906890869140625 : Int) * 584046548317579739625385944166486308939627142627073032163187694969619324621553503673814477828841648248038240057037620223164123643495575421) * (1481209773149226308134708345685128716214494916877782148003041907257424593782228318631626493193022143186861307865126482664467608945338717003349380438272489650388992 : Int) = (70734236552860781468560348860139300830461263750418706534174521961213761042193669393874781838338951791735258234925903045537998225186173193226598269596524277376925 : Int) * 584046548317579739625385944166486308939627142627073032163187694969619324621553503673814477828841648248038240057037620223164123643495575421 * 19236490560379562443307900593313359950837596323088079844195349444901618101067900241969175236273014846582614387858785489148929986303100220822719226471071294160896 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogP6) / ((1 : Rat) - (q11EdgeS002G019082F00LogY ^ 2))))) = N3.frac (70734236552860781468560348860139300830461263750418706534174521961213761042193669393874781838338951791735258234925903045537998225186173193226598269596524277376925) (1481209773149226308134708345685128716214494916877782148003041907257424593782228318631626493193022143186861307865126482664467608945338717003349380438272489650388992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1481209773149226308134708345685128716214494916877782148003041907257424593782228318631626493193022143186861307865126482664467608945338717003349380438272489650388992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1153292014801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1481209773149226308134708345685128716214494916877782148003041907257424593782228318631626493193022143186861307865126482664467608945338717003349380438272489650388992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((70734236552860781468560348860139300830461263750418706534174521961213761042193669393874781838338951791735258234925903045537998225186173193226598269596524277376925 : Int) * 1153292014801 + (1 : Int) * 1481209773149226308134708345685128716214494916877782148003041907257424593782228318631626493193022143186861307865126482664467608945338717003349380438272489650388992) * (1481209773149226308134708345685128716214494916877782148003041907257424593782228318631626493193022143186861307865126482664467608945338717003349380438272489650388992 : Int) = (70734236554145113410635581527563673526306711776595961454375331534254118052115788414838201934335495297064508520897389733385613586978254157163526965688119250364317 : Int) * 1481209773149226308134708345685128716214494916877782148003041907257424593782228318631626493193022143186861307865126482664467608945338717003349380438272489650388992 * 1153292014801 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogP6) / ((1 : Rat) - (q11EdgeS002G019082F00LogY ^ 2))))) + ((q11EdgeS002G019082F00LogUp - q11EdgeS002G019082F00LogDown) / q11EdgeS002G019082F00LogDown)) = N3.frac (70734236554145113410635581527563673526306711776595961454375331534254118052115788414838201934335495297064508520897389733385613586978254157163526965688119250364317) (1481209773149226308134708345685128716214494916877782148003041907257424593782228318631626493193022143186861307865126482664467608945338717003349380438272489650388992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G019082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1481209773149226308134708345685128716214494916877782148003041907257424593782228318631626493193022143186861307865126482664467608945338717003349380438272489650388992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (706295858931172517840723202555240972621200045050517152787705377224647805110086592975438353153716155618124631817401162464364819023770674230265321940551991296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((70734236554145113410635581527563673526306711776595961454375331534254118052115788414838201934335495297064508520897389733385613586978254157163526965688119250364317 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1481209773149226308134708345685128716214494916877782148003041907257424593782228318631626493193022143186861307865126482664467608945338717003349380438272489650388992) * (706295858931172517840723202555240972621200045050517152787705377224647805110086592975438353153716155618124631817401162464364819023770674230265321940551991296000000000000000000000 : Int) = (1502429662124067455112369237669603973111695244148612343189946396782708266484234566579521500588205791117845086388706103331728295161330774669476263716727332965948353349485626367809 : Int) * 1481209773149226308134708345685128716214494916877782148003041907257424593782228318631626493193022143186861307865126482664467608945338717003349380438272489650388992 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogP6) / ((1 : Rat) - (q11EdgeS002G019082F00LogY ^ 2))))) + ((q11EdgeS002G019082F00LogUp - q11EdgeS002G019082F00LogDown) / q11EdgeS002G019082F00LogDown)) + ((q11EdgeS002G019082F00LogK : Rat) * L2.hi)) = N3.frac (1502429662124067455112369237669603973111695244148612343189946396782708266484234566579521500588205791117845086388706103331728295161330774669476263716727332965948353349485626367809) (706295858931172517840723202555240972621200045050517152787705377224647805110086592975438353153716155618124631817401162464364819023770674230265321940551991296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (706295858931172517840723202555240972621200045050517152787705377224647805110086592975438353153716155618124631817401162464364819023770674230265321940551991296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2338876637221 : Int) * 706295858931172517840723202555240972621200045050517152787705377224647805110086592975438353153716155618124631817401162464364819023770674230265321940551991296000000000000000000000 ≤ (1502429662123455037914489621151287490517879218539837278475132951603426367756633127595368157011591717212964472013017533081182836322079215368968996367203404814029136172421294612671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247163588585967565238027323869853586812060579271420359415214539096981257118930921258494541886379169937330683529391955906892491993138831651654773058908445614099838823150645149696 rfl
  have hInt114 : (1502429662123455037914489621151287490517879218539837278475132951603426367756633127595368157011591717212964472013017533081182836322079215368968996367203404814029136172421294612671 : Int) * 1099511627776 < ((2338876637221 : Int)+1) * 706295858931172517840723202555240972621200045050517152787705377224647805110086592975438353153716155618124631817401162464364819023770674230265321940551991296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 459132270345204952602695878685387385809139465779096793372490838127666547991155671716943811267336985680793948288009206557472327030631842578610548881643545681900161176849354850303 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogP6) / ((1 : Rat) - (q11EdgeS002G019082F00LogY ^ 2))))) + ((q11EdgeS002G019082F00LogK : Rat) * L2.lo))) = N3.frac (2338876637221) 1099511627776 := root129_rdn_cert (2338876637221 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (706295858931172517840723202555240972621200045050517152787705377224647805110086592975438353153716155618124631817401162464364819023770674230265321940551991296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2338876637223 : Int)-1) * 706295858931172517840723202555240972621200045050517152787705377224647805110086592975438353153716155618124631817401162464364819023770674230265321940551991296000000000000000000000 < (1502429662124067455112369237669603973111695244148612343189946396782708266484234566579521500588205791117845086388706103331728295161330774669476263716727332965948353349485626367809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214227559773428901142117617172041562770033288245175535870289782629374849635230993398990354438711917479491928727356393672817161016305623414060832096726351127762859984620076662783 rfl
  have hInt118 : (1502429662124067455112369237669603973111695244148612343189946396782708266484234566579521500588205791117845086388706103331728295161330774669476263716727332965948353349485626367809 : Int) * 1099511627776 ≤ (2338876637223 : Int) * 706295858931172517840723202555240972621200045050517152787705377224647805110086592975438353153716155618124631817401162464364819023770674230265321940551991296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 492068299157743616698605585383199409851166756805341616917415594595272955474855599576447998715004238138632703090044768791547658007465050816204489843825640168237140015379923337216 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogP6) / ((1 : Rat) - (q11EdgeS002G019082F00LogY ^ 2))))) + ((q11EdgeS002G019082F00LogUp - q11EdgeS002G019082F00LogDown) / q11EdgeS002G019082F00LogDown)) + ((q11EdgeS002G019082F00LogK : Rat) * L2.hi))) = N3.frac (2338876637223) 1099511627776 := root129_rup_cert (2338876637223 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G019082F00LogPositive.lo = N3.frac (2338876637221) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G019082F00LogPositive.hi = N3.frac (2338876637223) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2338876637221 : Int) * 1099511627776 = (2338876637221 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogP6) / ((1 : Rat) - (q11EdgeS002G019082F00LogY ^ 2))))) + ((q11EdgeS002G019082F00LogK : Rat) * L2.lo))) = q11EdgeS002G019082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2338876637223 : Int) * 1099511627776 = (2338876637223 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082F00LogY * q11EdgeS002G019082F00LogP6) / ((1 : Rat) - (q11EdgeS002G019082F00LogY ^ 2))))) + ((q11EdgeS002G019082F00LogUp - q11EdgeS002G019082F00LogDown) / q11EdgeS002G019082F00LogDown)) + ((q11EdgeS002G019082F00LogK : Rat) * L2.hi))) = q11EdgeS002G019082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G019082F00LogValue : QI := ⟨((2338876637221 : Rat) / 1099511627776), ((2338876637223 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082F00LogValue_exact : logI q11EdgeS002G019082F00LogArgument = q11EdgeS002G019082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G019082F00LogArgument q11EdgeS002G019082F00LogK q11EdgeS002G019082F00LogPositive q11EdgeS002G019082F00LogValue q11EdgeS002G019082F00LogK_exact q11EdgeS002G019082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F00LogArgument = N3.frac (13265178727561537470987267134654913668874841) (1580824508048140089032503051281396025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1580824508048140089032503051281396025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580824508048140089032503051281396024999999 rfl
  have hInt7 : (0 : Int) * 1580824508048140089032503051281396025000000 < (13265178727561537470987267134654913668874841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265178727561537470987267134654913668874840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G019082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082F00LogPositive.lo = N3.frac (2338876637221) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G019082F00LogPositive.hi = N3.frac (2338876637223) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G019082F00LogValue.lo = N3.frac (2338876637221) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G019082F00LogValue.hi = N3.frac (2338876637223) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2338876637221 : Int) * 1099511627776 = (2338876637221 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G019082F00LogPositive.lo = q11EdgeS002G019082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2338876637223 : Int) * 1099511627776 = (2338876637223 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G019082F00LogPositive.hi = q11EdgeS002G019082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G019082F00AtanMagnitude : Rat := ((3635556491582094253221 : Rat) / 218878331675000000000)
def q11EdgeS002G019082F00AtanReduced : Rat := ((218878331675000000000 : Rat) / 3635556491582094253221)
def q11EdgeS002G019082F00AtanRatio : Rat := ((218878331675000000000 : Rat) / 3635556491582094253221)
def q11EdgeS002G019082F00AtanDown : Rat := ((16548998159 : Rat) / 274877906944)
def q11EdgeS002G019082F00AtanUp : Rat := ((66195992637 : Rat) / 1099511627776)
def q11EdgeS002G019082F00AtanIndex : Nat := 0
theorem q11EdgeS002G019082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G019082F00AtanArgument = q11EdgeS002G019082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G019082F00AtanArgument = N3.frac (3635556491582094253221) (218878331675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (0 : Int) * 218878331675000000000 ≤ (3635556491582094253221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3635556491582094253221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G019082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G019082F00AtanMagnitude = N3.frac (3635556491582094253221) (218878331675000000000) := rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3635556491582094253221 : Int) * 218878331675000000000 = (3635556491582094253221 : Int) * 218878331675000000000 := rfl
  have hBridge11 : q11EdgeS002G019082F00AtanArgument = q11EdgeS002G019082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G019082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G019082F00AtanMagnitude = q11EdgeS002G019082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G019082F00AtanMagnitude = N3.frac (3635556491582094253221) (218878331675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (1 : Int) * 218878331675000000000 < (3635556491582094253221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3416678159907094253220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G019082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3635556491582094253221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3635556491582094253221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 218878331675000000000 * (3635556491582094253221 : Int) = (218878331675000000000 : Int) * 1 * (3635556491582094253221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G019082F00AtanMagnitude) = N3.frac (218878331675000000000) (3635556491582094253221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G019082F00AtanReduced = N3.frac (218878331675000000000) (3635556491582094253221) := rfl
  have hInt14 : (3635556491582094253221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3635556491582094253221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (218878331675000000000 : Int) * 3635556491582094253221 = (218878331675000000000 : Int) * 3635556491582094253221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G019082F00AtanMagnitude) = q11EdgeS002G019082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G019082F00AtanIndex_exact : atIdx q11EdgeS002G019082F00AtanReduced = q11EdgeS002G019082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G019082F00AtanReduced = N3.frac (218878331675000000000) (3635556491582094253221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3635556491582094253221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3635556491582094253220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (218878331675000000000 : Int) * 8 < (1 : Int) * 3635556491582094253221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1884529838182094253220 rfl
  have hBridge13 : q11EdgeS002G019082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G019082F00AtanIndex]
theorem q11EdgeS002G019082F00AtanRatio_exact : (q11EdgeS002G019082F00AtanReduced - (q11EdgeS002G019082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G019082F00AtanReduced * ((q11EdgeS002G019082F00AtanIndex : Rat) / 4)) = q11EdgeS002G019082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G019082F00AtanReduced = N3.frac (218878331675000000000) (3635556491582094253221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G019082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G019082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G019082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G019082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3635556491582094253221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3635556491582094253221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((218878331675000000000 : Int) * 1 - (0 : Int) * 3635556491582094253221) * (3635556491582094253221 : Int) = (218878331675000000000 : Int) * 3635556491582094253221 * 1 := rfl
  have hBridge16 : (q11EdgeS002G019082F00AtanReduced - ((q11EdgeS002G019082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (218878331675000000000) (3635556491582094253221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3635556491582094253221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (218878331675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3635556491582094253221 * 1 := rfl
  have hBridge22 : (q11EdgeS002G019082F00AtanReduced * ((q11EdgeS002G019082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G019082F00AtanReduced * ((q11EdgeS002G019082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3635556491582094253221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3635556491582094253221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (218878331675000000000 : Int) * 1 * (3635556491582094253221 : Int) = (218878331675000000000 : Int) * 3635556491582094253221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082F00AtanReduced - ((q11EdgeS002G019082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082F00AtanReduced * ((q11EdgeS002G019082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (218878331675000000000) (3635556491582094253221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G019082F00AtanRatio = N3.frac (218878331675000000000) (3635556491582094253221) := rfl
  have hInt35 : (3635556491582094253221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3635556491582094253221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (218878331675000000000 : Int) * 3635556491582094253221 = (218878331675000000000 : Int) * 3635556491582094253221 := rfl
  have hBridge38 : ((q11EdgeS002G019082F00AtanReduced - ((q11EdgeS002G019082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082F00AtanReduced * ((q11EdgeS002G019082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G019082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G019082F00AtanDown_exact : rdn q11EdgeS002G019082F00AtanRatio = q11EdgeS002G019082F00AtanDown := by
  have hBridge1 : q11EdgeS002G019082F00AtanRatio = N3.frac (218878331675000000000) (3635556491582094253221) := rfl
  have hInt2 : 0 < (3635556491582094253221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (66195992636 : Int) * 3635556491582094253221 ≤ (218878331675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344163429124764719444 rfl
  have hInt4 : (218878331675000000000 : Int) * 1099511627776 < ((66195992636 : Int)+1) * 3635556491582094253221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3291393062457329533776 rfl
  have hBridge5 : (rdn q11EdgeS002G019082F00AtanRatio) = N3.frac (66195992636) 1099511627776 := root129_rdn_cert (66195992636 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082F00AtanDown = N3.frac (16548998159) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66195992636 : Int) * 274877906944 = (16548998159 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G019082F00AtanRatio) = q11EdgeS002G019082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G019082F00AtanUp_exact : rup q11EdgeS002G019082F00AtanRatio = q11EdgeS002G019082F00AtanUp := by
  have hBridge1 : q11EdgeS002G019082F00AtanRatio = N3.frac (218878331675000000000) (3635556491582094253221) := rfl
  have hInt2 : 0 < (3635556491582094253221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((66195992637 : Int)-1) * 3635556491582094253221 < (218878331675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344163429124764719443 rfl
  have hInt4 : (218878331675000000000 : Int) * 1099511627776 ≤ (66195992637 : Int) * 3635556491582094253221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3291393062457329533777 rfl
  have hBridge5 : (rup q11EdgeS002G019082F00AtanRatio) = N3.frac (66195992637) 1099511627776 := root129_rup_cert (66195992637 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082F00AtanUp = N3.frac (66195992637) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66195992637 : Int) * 1099511627776 = (66195992637 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G019082F00AtanRatio) = q11EdgeS002G019082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G019082F00AtanH0 : Rat := ((8522709676443552549189924515008935346648513458828542555320176988317354068244073719780290110638724573365761203914001573 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G019082F00AtanH1 : Rat := ((37562767926580330950488631239115410895744006623930065045609983536048471588470490624867132389307 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G019082F00AtanH2 : Rat := ((298160122856829522807307685790309606315326475546393753806211431873320933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G019082F00AtanH3 : Rat := ((563601451954521908565255385370085971530758118015 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G019082F00AtanH4 : Rat := ((828671676924458289106967 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G019082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082F00AtanP1 : Rat := ((273869340066585389281 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G019082F00AtanP2 : Rat := ((75004415428506993236494703145702309696961 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G019082F00AtanP3 : Rat := ((20541409755485225622164248833292249298033432629052969327675041 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G019082F00AtanP4 : Rat := ((5625662333772057885842726972665440272653593984402856634168786446195135451652635521 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G019082F00AtanP5 : Rat := ((1540696430787600120095214407253386002498586819866274974829611043934969308733968854733640630955393250401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G019082F00AtanP6 : Rat := ((421949514742743596682236734297278239361652700271200457668273932621599175509455011297296824857506319906299923864390494351681 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G019082F00AtanH6_exact : hsum (-q11EdgeS002G019082F00AtanDown ^ 2) 6 0 = q11EdgeS002G019082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G019082F00AtanDown = N3.frac (16548998159) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16548998159 : Int) * (16548998159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (273869340066585389281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F00AtanDown ^ 2) = (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) := pow_two q11EdgeS002G019082F00AtanDown
  have hBridge8 : (q11EdgeS002G019082F00AtanDown ^ 2) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F00AtanDown ^ 2)) = N3.frac (-273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G019082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G019082F00AtanH5_exact : hsum (-q11EdgeS002G019082F00AtanDown ^ 2) 5 1 = q11EdgeS002G019082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G019082F00AtanDown = N3.frac (16548998159) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16548998159 : Int) * (16548998159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (273869340066585389281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F00AtanDown ^ 2) = (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) := pow_two q11EdgeS002G019082F00AtanDown
  have hBridge8 : (q11EdgeS002G019082F00AtanDown ^ 2) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F00AtanDown ^ 2)) = N3.frac (-273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-273869340066585389281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F00AtanDown ^ 2)) * q11EdgeS002G019082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082F00AtanDown ^ 2)) * q11EdgeS002G019082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082F00AtanDown ^ 2)) * q11EdgeS002G019082F00AtanH6)) = q11EdgeS002G019082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F00AtanDown ^ 2) 5 0 q11EdgeS002G019082F00AtanH6 q11EdgeS002G019082F00AtanH5 q11EdgeS002G019082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_471080dded6334ee : q11EdgeS002G019082F00AtanH4 = N3.frac (828671676924458289106967) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G019082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F00AtanH4_exact : hsum (-q11EdgeS002G019082F00AtanDown ^ 2) 4 2 = q11EdgeS002G019082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G019082F00AtanDown = N3.frac (16548998159) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16548998159 : Int) * (16548998159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (273869340066585389281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F00AtanDown ^ 2) = (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) := pow_two q11EdgeS002G019082F00AtanDown
  have hBridge8 : (q11EdgeS002G019082F00AtanDown ^ 2) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F00AtanDown ^ 2)) = N3.frac (-273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F00AtanH4 = N3.frac (828671676924458289106967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_471080dded6334ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-273869340066585389281 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-273869340066585389281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F00AtanDown ^ 2)) * q11EdgeS002G019082F00AtanH5) = N3.frac (-273869340066585389281) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-273869340066585389281 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828671676924458289106967 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082F00AtanDown ^ 2)) * q11EdgeS002G019082F00AtanH5)) = N3.frac (828671676924458289106967) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828671676924458289106967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828671676924458289106967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082F00AtanDown ^ 2)) * q11EdgeS002G019082F00AtanH5)) = q11EdgeS002G019082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F00AtanDown ^ 2) 4 1 q11EdgeS002G019082F00AtanH5 q11EdgeS002G019082F00AtanH4 q11EdgeS002G019082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f5cdec59a9f72269 : q11EdgeS002G019082F00AtanH3 = N3.frac (563601451954521908565255385370085971530758118015) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G019082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F00AtanH3_exact : hsum (-q11EdgeS002G019082F00AtanDown ^ 2) 3 3 = q11EdgeS002G019082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G019082F00AtanDown = N3.frac (16548998159) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16548998159 : Int) * (16548998159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (273869340066585389281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F00AtanDown ^ 2) = (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) := pow_two q11EdgeS002G019082F00AtanDown
  have hBridge8 : (q11EdgeS002G019082F00AtanDown ^ 2) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F00AtanDown ^ 2)) = N3.frac (-273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F00AtanH3 = N3.frac (563601451954521908565255385370085971530758118015) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f5cdec59a9f72269
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F00AtanH4 = N3.frac (828671676924458289106967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_471080dded6334ee
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-273869340066585389281 : Int) * (828671676924458289106967 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-226947765291172047689408361702014639544220727 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F00AtanDown ^ 2)) * q11EdgeS002G019082F00AtanH4) = N3.frac (-226947765291172047689408361702014639544220727) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-226947765291172047689408361702014639544220727 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563601451954521908565255385370085971530758118015 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082F00AtanDown ^ 2)) * q11EdgeS002G019082F00AtanH4)) = N3.frac (563601451954521908565255385370085971530758118015) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563601451954521908565255385370085971530758118015 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563601451954521908565255385370085971530758118015 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082F00AtanDown ^ 2)) * q11EdgeS002G019082F00AtanH4)) = q11EdgeS002G019082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F00AtanDown ^ 2) 3 2 q11EdgeS002G019082F00AtanH4 q11EdgeS002G019082F00AtanH3 q11EdgeS002G019082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2d449f979a6027e9 : q11EdgeS002G019082F00AtanH2 = N3.frac (298160122856829522807307685790309606315326475546393753806211431873320933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G019082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F00AtanH2_exact : hsum (-q11EdgeS002G019082F00AtanDown ^ 2) 2 4 = q11EdgeS002G019082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G019082F00AtanDown = N3.frac (16548998159) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16548998159 : Int) * (16548998159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (273869340066585389281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F00AtanDown ^ 2) = (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) := pow_two q11EdgeS002G019082F00AtanDown
  have hBridge8 : (q11EdgeS002G019082F00AtanDown ^ 2) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F00AtanDown ^ 2)) = N3.frac (-273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F00AtanH2 = N3.frac (298160122856829522807307685790309606315326475546393753806211431873320933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2d449f979a6027e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F00AtanH3 = N3.frac (563601451954521908565255385370085971530758118015) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f5cdec59a9f72269
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-273869340066585389281 : Int) * (563601451954521908565255385370085971530758118015 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-154353157707354247192035498912811718792436362147222772853079713997215 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F00AtanDown ^ 2)) * q11EdgeS002G019082F00AtanH3) = N3.frac (-154353157707354247192035498912811718792436362147222772853079713997215) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-154353157707354247192035498912811718792436362147222772853079713997215 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298160122856829522807307685790309606315326475546393753806211431873320933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082F00AtanDown ^ 2)) * q11EdgeS002G019082F00AtanH3)) = N3.frac (298160122856829522807307685790309606315326475546393753806211431873320933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298160122856829522807307685790309606315326475546393753806211431873320933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298160122856829522807307685790309606315326475546393753806211431873320933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082F00AtanDown ^ 2)) * q11EdgeS002G019082F00AtanH3)) = q11EdgeS002G019082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F00AtanDown ^ 2) 2 3 q11EdgeS002G019082F00AtanH3 q11EdgeS002G019082F00AtanH2 q11EdgeS002G019082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ad04f1342e65650c : q11EdgeS002G019082F00AtanH1 = N3.frac (37562767926580330950488631239115410895744006623930065045609983536048471588470490624867132389307) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G019082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F00AtanH1_exact : hsum (-q11EdgeS002G019082F00AtanDown ^ 2) 1 5 = q11EdgeS002G019082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G019082F00AtanDown = N3.frac (16548998159) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16548998159 : Int) * (16548998159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (273869340066585389281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F00AtanDown ^ 2) = (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) := pow_two q11EdgeS002G019082F00AtanDown
  have hBridge8 : (q11EdgeS002G019082F00AtanDown ^ 2) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F00AtanDown ^ 2)) = N3.frac (-273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F00AtanH1 = N3.frac (37562767926580330950488631239115410895744006623930065045609983536048471588470490624867132389307) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ad04f1342e65650c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F00AtanH2 = N3.frac (298160122856829522807307685790309606315326475546393753806211431873320933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2d449f979a6027e9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-273869340066585389281 : Int) * (298160122856829522807307685790309606315326475546393753806211431873320933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-81656916080971923752245082689897520487129291016436866145891968020494831155971705402051119173 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F00AtanDown ^ 2)) * q11EdgeS002G019082F00AtanH2) = N3.frac (-81656916080971923752245082689897520487129291016436866145891968020494831155971705402051119173) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-81656916080971923752245082689897520487129291016436866145891968020494831155971705402051119173 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37562767926580330950488631239115410895744006623930065045609983536048471588470490624867132389307 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082F00AtanDown ^ 2)) * q11EdgeS002G019082F00AtanH2)) = N3.frac (37562767926580330950488631239115410895744006623930065045609983536048471588470490624867132389307) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37562767926580330950488631239115410895744006623930065045609983536048471588470490624867132389307 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37562767926580330950488631239115410895744006623930065045609983536048471588470490624867132389307 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082F00AtanDown ^ 2)) * q11EdgeS002G019082F00AtanH2)) = q11EdgeS002G019082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F00AtanDown ^ 2) 1 4 q11EdgeS002G019082F00AtanH2 q11EdgeS002G019082F00AtanH1 q11EdgeS002G019082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_02ca7e3a3a562df9 : q11EdgeS002G019082F00AtanH0 = N3.frac (8522709676443552549189924515008935346648513458828542555320176988317354068244073719780290110638724573365761203914001573) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G019082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F00AtanH0_exact : hsum (-q11EdgeS002G019082F00AtanDown ^ 2) 0 6 = q11EdgeS002G019082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G019082F00AtanDown = N3.frac (16548998159) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16548998159 : Int) * (16548998159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (273869340066585389281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082F00AtanDown ^ 2) = (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) := pow_two q11EdgeS002G019082F00AtanDown
  have hBridge8 : (q11EdgeS002G019082F00AtanDown ^ 2) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082F00AtanDown ^ 2)) = N3.frac (-273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082F00AtanH0 = N3.frac (8522709676443552549189924515008935346648513458828542555320176988317354068244073719780290110638724573365761203914001573) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_02ca7e3a3a562df9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082F00AtanH1 = N3.frac (37562767926580330950488631239115410895744006623930065045609983536048471588470490624867132389307) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ad04f1342e65650c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-273869340066585389281 : Int) * (37562767926580330950488631239115410895744006623930065045609983536048471588470490624867132389307 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-10287290463126855219255106678416018014067576931630738707375302039610052895790953254111925184789970096424170236818267 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082F00AtanDown ^ 2)) * q11EdgeS002G019082F00AtanH1) = N3.frac (-10287290463126855219255106678416018014067576931630738707375302039610052895790953254111925184789970096424170236818267) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-10287290463126855219255106678416018014067576931630738707375302039610052895790953254111925184789970096424170236818267 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8522709676443552549189924515008935346648513458828542555320176988317354068244073719780290110638724573365761203914001573 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082F00AtanDown ^ 2)) * q11EdgeS002G019082F00AtanH1)) = N3.frac (8522709676443552549189924515008935346648513458828542555320176988317354068244073719780290110638724573365761203914001573) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8522709676443552549189924515008935346648513458828542555320176988317354068244073719780290110638724573365761203914001573 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8522709676443552549189924515008935346648513458828542555320176988317354068244073719780290110638724573365761203914001573 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082F00AtanDown ^ 2)) * q11EdgeS002G019082F00AtanH1)) = q11EdgeS002G019082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082F00AtanDown ^ 2) 0 5 q11EdgeS002G019082F00AtanH1 q11EdgeS002G019082F00AtanH0 q11EdgeS002G019082F00AtanH1_exact hBridge33
theorem q11EdgeS002G019082F00AtanP0_exact : (q11EdgeS002G019082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G019082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G019082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f3ddceff70a4c2a3 : q11EdgeS002G019082F00AtanP1 = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G019082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F00AtanP1_exact : (q11EdgeS002G019082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G019082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G019082F00AtanP1 = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f3ddceff70a4c2a3
  have hBridge2 : q11EdgeS002G019082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082F00AtanDown = N3.frac (16548998159) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16548998159 : Int) * (16548998159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (273869340066585389281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F00AtanDown ^ 2) = (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) := pow_two q11EdgeS002G019082F00AtanDown
  have hBridge10 : (q11EdgeS002G019082F00AtanDown ^ 2) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (273869340066585389281 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (273869340066585389281 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F00AtanP0 * (q11EdgeS002G019082F00AtanDown ^ 2)) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (273869340066585389281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (273869340066585389281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F00AtanP0 * (q11EdgeS002G019082F00AtanDown ^ 2)) = q11EdgeS002G019082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F00AtanDown ^ 2) 0 q11EdgeS002G019082F00AtanP0 q11EdgeS002G019082F00AtanP1 q11EdgeS002G019082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9992924f2e7b8015 : q11EdgeS002G019082F00AtanP2 = N3.frac (75004415428506993236494703145702309696961) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G019082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F00AtanP2_exact : (q11EdgeS002G019082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G019082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G019082F00AtanP2 = N3.frac (75004415428506993236494703145702309696961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9992924f2e7b8015
  have hBridge2 : q11EdgeS002G019082F00AtanP1 = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f3ddceff70a4c2a3
  have hBridge3 : q11EdgeS002G019082F00AtanDown = N3.frac (16548998159) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16548998159 : Int) * (16548998159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (273869340066585389281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F00AtanDown ^ 2) = (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) := pow_two q11EdgeS002G019082F00AtanDown
  have hBridge10 : (q11EdgeS002G019082F00AtanDown ^ 2) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (273869340066585389281 : Int) * (273869340066585389281 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (75004415428506993236494703145702309696961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F00AtanP1 * (q11EdgeS002G019082F00AtanDown ^ 2)) = N3.frac (75004415428506993236494703145702309696961) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75004415428506993236494703145702309696961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (75004415428506993236494703145702309696961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F00AtanP1 * (q11EdgeS002G019082F00AtanDown ^ 2)) = q11EdgeS002G019082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F00AtanDown ^ 2) 1 q11EdgeS002G019082F00AtanP1 q11EdgeS002G019082F00AtanP2 q11EdgeS002G019082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_07b465601ea17599 : q11EdgeS002G019082F00AtanP3 = N3.frac (20541409755485225622164248833292249298033432629052969327675041) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G019082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F00AtanP3_exact : (q11EdgeS002G019082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G019082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G019082F00AtanP3 = N3.frac (20541409755485225622164248833292249298033432629052969327675041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_07b465601ea17599
  have hBridge2 : q11EdgeS002G019082F00AtanP2 = N3.frac (75004415428506993236494703145702309696961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9992924f2e7b8015
  have hBridge3 : q11EdgeS002G019082F00AtanDown = N3.frac (16548998159) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16548998159 : Int) * (16548998159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (273869340066585389281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F00AtanDown ^ 2) = (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) := pow_two q11EdgeS002G019082F00AtanDown
  have hBridge10 : (q11EdgeS002G019082F00AtanDown ^ 2) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75004415428506993236494703145702309696961 : Int) * (273869340066585389281 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (20541409755485225622164248833292249298033432629052969327675041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F00AtanP2 * (q11EdgeS002G019082F00AtanDown ^ 2)) = N3.frac (20541409755485225622164248833292249298033432629052969327675041) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20541409755485225622164248833292249298033432629052969327675041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (20541409755485225622164248833292249298033432629052969327675041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F00AtanP2 * (q11EdgeS002G019082F00AtanDown ^ 2)) = q11EdgeS002G019082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F00AtanDown ^ 2) 2 q11EdgeS002G019082F00AtanP2 q11EdgeS002G019082F00AtanP3 q11EdgeS002G019082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3d5055957948043f : q11EdgeS002G019082F00AtanP4 = N3.frac (5625662333772057885842726972665440272653593984402856634168786446195135451652635521) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G019082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F00AtanP4_exact : (q11EdgeS002G019082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G019082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G019082F00AtanP4 = N3.frac (5625662333772057885842726972665440272653593984402856634168786446195135451652635521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3d5055957948043f
  have hBridge2 : q11EdgeS002G019082F00AtanP3 = N3.frac (20541409755485225622164248833292249298033432629052969327675041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_07b465601ea17599
  have hBridge3 : q11EdgeS002G019082F00AtanDown = N3.frac (16548998159) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16548998159 : Int) * (16548998159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (273869340066585389281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F00AtanDown ^ 2) = (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) := pow_two q11EdgeS002G019082F00AtanDown
  have hBridge10 : (q11EdgeS002G019082F00AtanDown ^ 2) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20541409755485225622164248833292249298033432629052969327675041 : Int) * (273869340066585389281 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (5625662333772057885842726972665440272653593984402856634168786446195135451652635521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F00AtanP3 * (q11EdgeS002G019082F00AtanDown ^ 2)) = N3.frac (5625662333772057885842726972665440272653593984402856634168786446195135451652635521) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5625662333772057885842726972665440272653593984402856634168786446195135451652635521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (5625662333772057885842726972665440272653593984402856634168786446195135451652635521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F00AtanP3 * (q11EdgeS002G019082F00AtanDown ^ 2)) = q11EdgeS002G019082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F00AtanDown ^ 2) 3 q11EdgeS002G019082F00AtanP3 q11EdgeS002G019082F00AtanP4 q11EdgeS002G019082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f75bbe9a13164339 : q11EdgeS002G019082F00AtanP5 = N3.frac (1540696430787600120095214407253386002498586819866274974829611043934969308733968854733640630955393250401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G019082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F00AtanP5_exact : (q11EdgeS002G019082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G019082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G019082F00AtanP5 = N3.frac (1540696430787600120095214407253386002498586819866274974829611043934969308733968854733640630955393250401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f75bbe9a13164339
  have hBridge2 : q11EdgeS002G019082F00AtanP4 = N3.frac (5625662333772057885842726972665440272653593984402856634168786446195135451652635521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3d5055957948043f
  have hBridge3 : q11EdgeS002G019082F00AtanDown = N3.frac (16548998159) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16548998159 : Int) * (16548998159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (273869340066585389281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F00AtanDown ^ 2) = (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) := pow_two q11EdgeS002G019082F00AtanDown
  have hBridge10 : (q11EdgeS002G019082F00AtanDown ^ 2) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5625662333772057885842726972665440272653593984402856634168786446195135451652635521 : Int) * (273869340066585389281 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1540696430787600120095214407253386002498586819866274974829611043934969308733968854733640630955393250401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F00AtanP4 * (q11EdgeS002G019082F00AtanDown ^ 2)) = N3.frac (1540696430787600120095214407253386002498586819866274974829611043934969308733968854733640630955393250401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1540696430787600120095214407253386002498586819866274974829611043934969308733968854733640630955393250401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1540696430787600120095214407253386002498586819866274974829611043934969308733968854733640630955393250401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F00AtanP4 * (q11EdgeS002G019082F00AtanDown ^ 2)) = q11EdgeS002G019082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F00AtanDown ^ 2) 4 q11EdgeS002G019082F00AtanP4 q11EdgeS002G019082F00AtanP5 q11EdgeS002G019082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6a1855c1480e1741 : q11EdgeS002G019082F00AtanP6 = N3.frac (421949514742743596682236734297278239361652700271200457668273932621599175509455011297296824857506319906299923864390494351681) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G019082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F00AtanP6_exact : (q11EdgeS002G019082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G019082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G019082F00AtanP6 = N3.frac (421949514742743596682236734297278239361652700271200457668273932621599175509455011297296824857506319906299923864390494351681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_6a1855c1480e1741
  have hBridge2 : q11EdgeS002G019082F00AtanP5 = N3.frac (1540696430787600120095214407253386002498586819866274974829611043934969308733968854733640630955393250401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f75bbe9a13164339
  have hBridge3 : q11EdgeS002G019082F00AtanDown = N3.frac (16548998159) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16548998159 : Int) * (16548998159 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (273869340066585389281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082F00AtanDown ^ 2) = (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanDown) := pow_two q11EdgeS002G019082F00AtanDown
  have hBridge10 : (q11EdgeS002G019082F00AtanDown ^ 2) = N3.frac (273869340066585389281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1540696430787600120095214407253386002498586819866274974829611043934969308733968854733640630955393250401 : Int) * (273869340066585389281 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (421949514742743596682236734297278239361652700271200457668273932621599175509455011297296824857506319906299923864390494351681 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082F00AtanP5 * (q11EdgeS002G019082F00AtanDown ^ 2)) = N3.frac (421949514742743596682236734297278239361652700271200457668273932621599175509455011297296824857506319906299923864390494351681) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (421949514742743596682236734297278239361652700271200457668273932621599175509455011297296824857506319906299923864390494351681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (421949514742743596682236734297278239361652700271200457668273932621599175509455011297296824857506319906299923864390494351681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082F00AtanP5 * (q11EdgeS002G019082F00AtanDown ^ 2)) = q11EdgeS002G019082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082F00AtanDown ^ 2) 5 q11EdgeS002G019082F00AtanP5 q11EdgeS002G019082F00AtanP6 q11EdgeS002G019082F00AtanP5_exact hBridge19
def q11EdgeS002G019082F00AtanSeries : QI := ⟨((138539120104308162772941223703142247614466491410891339741779570915176537874312967386380509820195868573067092934937065597692549700708446258642698168848441 : Rat) / (45045 * 2 ^ 494)), ((138539120106403599985531819589216563150134033465548876761468299264143800818230462358663020478684340761714026409704328095322695597863979304652357946421191 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G019082F00AtanShifted : QI := ⟨((138539120104308162772941223703142247614466491410891339741779570915176537874312967386380509820195868573067092934937065597692549700708446258642698168848441 : Rat) / (45045 * 2 ^ 494)), ((138539120106403599985531819589216563150134033465548876761468299264143800818230462358663020478684340761714026409704328095322695597863979304652357946421191 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G019082F00AtanPositive : QI := ⟨((66383846431313496500449076242728270449544712900377552946252778802460720625364859978893883873928509863053879311608509405255806337694533550314094666008708839844122289813 : Rat) / (859165191650390625 * 2 ^ 494)), ((66383846431353463793694584775363293073964772623327438787955619076780951733917701516073095376134389863256829624976712617172085472102347049269365070338665322984840010091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G019082F00AtanValue : QI := ⟨((1660992638727 : Rat) / 1099511627776), ((1660992638729 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_01f645005a5f1db4 : q11EdgeS002G019082F00AtanSeries.lo = N3.frac (138539120104308162772941223703142247614466491410891339741779570915176537874312967386380509820195868573067092934937065597692549700708446258642698168848441) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G019082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69415213ab3583c5 : q11EdgeS002G019082F00AtanSeries.hi = N3.frac (138539120106403599985531819589216563150134033465548876761468299264143800818230462358663020478684340761714026409704328095322695597863979304652357946421191) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G019082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F00AtanSeries_exact : atser q11EdgeS002G019082F00AtanRatio = q11EdgeS002G019082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G019082F00AtanRatio q11EdgeS002G019082F00AtanDown q11EdgeS002G019082F00AtanUp q11EdgeS002G019082F00AtanH0 q11EdgeS002G019082F00AtanP6 q11EdgeS002G019082F00AtanSeries
    q11EdgeS002G019082F00AtanDown_exact q11EdgeS002G019082F00AtanUp_exact q11EdgeS002G019082F00AtanH0_exact q11EdgeS002G019082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F00AtanDown = N3.frac (16548998159) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G019082F00AtanUp = N3.frac (66195992637) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G019082F00AtanH0 = N3.frac (8522709676443552549189924515008935346648513458828542555320176988317354068244073719780290110638724573365761203914001573) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_02ca7e3a3a562df9
  have hBridge7 : q11EdgeS002G019082F00AtanP6 = N3.frac (421949514742743596682236734297278239361652700271200457668273932621599175509455011297296824857506319906299923864390494351681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_6a1855c1480e1741
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (16548998159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16548998159 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G019082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16548998159 : Int) * (8522709676443552549189924515008935346648513458828542555320176988317354068244073719780290110638724573365761203914001573 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (141042306745155836803963817740231838920236276050240273044646764635218056983122336351304302925446159278738042597206435625900104107 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanH0) = N3.frac (141042306745155836803963817740231838920236276050240273044646764635218056983122336351304302925446159278738042597206435625900104107) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16548998159 : Int) * (421949514742743596682236734297278239361652700271200457668273932621599175509455011297296824857506319906299923864390494351681 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (6982841742668607140103374223887829741906751871985475174672222743662534799141888869052289356243417525460222492533638456683068767555279 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanP6) = N3.frac (6982841742668607140103374223887829741906751871985475174672222743662534799141888869052289356243417525460222492533638456683068767555279) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6982841742668607140103374223887829741906751871985475174672222743662534799141888869052289356243417525460222492533638456683068767555279 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (6982841742668607140103374223887829741906751871985475174672222743662534799141888869052289356243417525460222492533638456683068767555279 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanP6) / (13 : Rat)) = N3.frac (6982841742668607140103374223887829741906751871985475174672222743662534799141888869052289356243417525460222492533638456683068767555279) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((141042306745155836803963817740231838920236276050240273044646764635218056983122336351304302925446159278738042597206435625900104107 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (6982841742668607140103374223887829741906751871985475174672222743662534799141888869052289356243417525460222492533638456683068767555279 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (138539120104308162772941223703142247614466491410891339741779570915176537874312967386380509820195868573067092934937065597692549700708446258642698168848441 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanH0) - ((q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanP6) / (13 : Rat))) = N3.frac (138539120104308162772941223703142247614466491410891339741779570915176537874312967386380509820195868573067092934937065597692549700708446258642698168848441) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((141042306745155836803963817740231838920236276050240273044646764635218056983122336351304302925446159278738042597206435625900104107 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (6982841742668607140103374223887829741906751871985475174672222743662534799141888869052289356243417525460222492533638456683068767555279 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (138539120104308211164034500396589728530849862953551451155570043774519498352816580967746667873485731105432331701820517037034422958822951072309257326931911 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanH0) + ((q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanP6) / (13 : Rat))) = N3.frac (138539120104308211164034500396589728530849862953551451155570043774519498352816580967746667873485731105432331701820517037034422958822951072309257326931911) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((66195992637 : Int) * 274877906944 - (16548998159 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G019082F00AtanUp - q11EdgeS002G019082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((138539120104308211164034500396589728530849862953551451155570043774519498352816580967746667873485731105432331701820517037034422958822951072309257326931911 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (138539120106403599985531819589216563150134033465548876761468299264143800818230462358663020478684340761714026409704328095322695597863979304652357946421191 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanH0) + ((q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G019082F00AtanUp - q11EdgeS002G019082F00AtanDown)) = N3.frac (138539120106403599985531819589216563150134033465548876761468299264143800818230462358663020478684340761714026409704328095322695597863979304652357946421191) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G019082F00AtanSeries.lo = N3.frac (138539120104308162772941223703142247614466491410891339741779570915176537874312967386380509820195868573067092934937065597692549700708446258642698168848441) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_01f645005a5f1db4
  have hBridge52 : q11EdgeS002G019082F00AtanSeries.hi = N3.frac (138539120106403599985531819589216563150134033465548876761468299264143800818230462358663020478684340761714026409704328095322695597863979304652357946421191) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69415213ab3583c5
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (138539120104308162772941223703142247614466491410891339741779570915176537874312967386380509820195868573067092934937065597692549700708446258642698168848441 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (138539120104308162772941223703142247614466491410891339741779570915176537874312967386380509820195868573067092934937065597692549700708446258642698168848441 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanH0) - ((q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanP6) / (13 : Rat))) = q11EdgeS002G019082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (138539120106403599985531819589216563150134033465548876761468299264143800818230462358663020478684340761714026409704328095322695597863979304652357946421191 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (138539120106403599985531819589216563150134033465548876761468299264143800818230462358663020478684340761714026409704328095322695597863979304652357946421191 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanH0) + ((q11EdgeS002G019082F00AtanDown * q11EdgeS002G019082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G019082F00AtanUp - q11EdgeS002G019082F00AtanDown)) = q11EdgeS002G019082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a5c00a96d1f4dca7 : q11EdgeS002G019082F00AtanShifted.lo = N3.frac (138539120104308162772941223703142247614466491410891339741779570915176537874312967386380509820195868573067092934937065597692549700708446258642698168848441) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G019082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_706c0869e55f98e8 : q11EdgeS002G019082F00AtanShifted.hi = N3.frac (138539120106403599985531819589216563150134033465548876761468299264143800818230462358663020478684340761714026409704328095322695597863979304652357946421191) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G019082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F00AtanShifted_exact : atanS q11EdgeS002G019082F00AtanReduced = q11EdgeS002G019082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G019082F00AtanReduced q11EdgeS002G019082F00AtanRatio q11EdgeS002G019082F00AtanIndex q11EdgeS002G019082F00AtanSeries q11EdgeS002G019082F00AtanShifted
    q11EdgeS002G019082F00AtanIndex_exact q11EdgeS002G019082F00AtanRatio_exact q11EdgeS002G019082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F00AtanSeries.lo = N3.frac (138539120104308162772941223703142247614466491410891339741779570915176537874312967386380509820195868573067092934937065597692549700708446258642698168848441) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_01f645005a5f1db4
  have hBridge5 : q11EdgeS002G019082F00AtanSeries.hi = N3.frac (138539120106403599985531819589216563150134033465548876761468299264143800818230462358663020478684340761714026409704328095322695597863979304652357946421191) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69415213ab3583c5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (138539120104308162772941223703142247614466491410891339741779570915176537874312967386380509820195868573067092934937065597692549700708446258642698168848441 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (138539120104308162772941223703142247614466491410891339741779570915176537874312967386380509820195868573067092934937065597692549700708446258642698168848441 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G019082F00AtanSeries.lo) = N3.frac (138539120104308162772941223703142247614466491410891339741779570915176537874312967386380509820195868573067092934937065597692549700708446258642698168848441) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (138539120106403599985531819589216563150134033465548876761468299264143800818230462358663020478684340761714026409704328095322695597863979304652357946421191 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (138539120106403599985531819589216563150134033465548876761468299264143800818230462358663020478684340761714026409704328095322695597863979304652357946421191 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G019082F00AtanSeries.hi) = N3.frac (138539120106403599985531819589216563150134033465548876761468299264143800818230462358663020478684340761714026409704328095322695597863979304652357946421191) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G019082F00AtanShifted.lo = N3.frac (138539120104308162772941223703142247614466491410891339741779570915176537874312967386380509820195868573067092934937065597692549700708446258642698168848441) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a5c00a96d1f4dca7
  have hBridge17 : q11EdgeS002G019082F00AtanShifted.hi = N3.frac (138539120106403599985531819589216563150134033465548876761468299264143800818230462358663020478684340761714026409704328095322695597863979304652357946421191) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_706c0869e55f98e8
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (138539120104308162772941223703142247614466491410891339741779570915176537874312967386380509820195868573067092934937065597692549700708446258642698168848441 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (138539120104308162772941223703142247614466491410891339741779570915176537874312967386380509820195868573067092934937065597692549700708446258642698168848441 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G019082F00AtanSeries.lo) = q11EdgeS002G019082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (138539120106403599985531819589216563150134033465548876761468299264143800818230462358663020478684340761714026409704328095322695597863979304652357946421191 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (138539120106403599985531819589216563150134033465548876761468299264143800818230462358663020478684340761714026409704328095322695597863979304652357946421191 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G019082F00AtanSeries.hi) = q11EdgeS002G019082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G019082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_552f598aab55b219 : q11EdgeS002G019082F00AtanPositive.lo = N3.frac (66383846431313496500449076242728270449544712900377552946252778802460720625364859978893883873928509863053879311608509405255806337694533550314094666008708839844122289813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G019082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_561c10bae6b9d8f3 : q11EdgeS002G019082F00AtanPositive.hi = N3.frac (66383846431353463793694584775363293073964772623327438787955619076780951733917701516073095376134389863256829624976712617172085472102347049269365070338665322984840010091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G019082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082F00AtanPositive_exact : atanP q11EdgeS002G019082F00AtanMagnitude = q11EdgeS002G019082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G019082F00AtanMagnitude q11EdgeS002G019082F00AtanReduced q11EdgeS002G019082F00AtanShifted q11EdgeS002G019082F00AtanPositive
    q11EdgeS002G019082F00AtanReduced_exact q11EdgeS002G019082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F00AtanMagnitude = N3.frac (3635556491582094253221) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (1 : Int) * 218878331675000000000 < (3635556491582094253221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3416678159907094253220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G019082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G019082F00AtanShifted.lo = N3.frac (138539120104308162772941223703142247614466491410891339741779570915176537874312967386380509820195868573067092934937065597692549700708446258642698168848441) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a5c00a96d1f4dca7
  have hBridge24 : q11EdgeS002G019082F00AtanShifted.hi = N3.frac (138539120106403599985531819589216563150134033465548876761468299264143800818230462358663020478684340761714026409704328095322695597863979304652357946421191) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_706c0869e55f98e8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (138539120106403599985531819589216563150134033465548876761468299264143800818230462358663020478684340761714026409704328095322695597863979304652357946421191 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66383846431313496500449076242728270449544712900377552946252778802460720625364859978893883873928509863053879311608509405255806337694533550314094666008708839844122289813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082F00AtanShifted.hi) = N3.frac (66383846431313496500449076242728270449544712900377552946252778802460720625364859978893883873928509863053879311608509405255806337694533550314094666008708839844122289813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (138539120104308162772941223703142247614466491410891339741779570915176537874312967386380509820195868573067092934937065597692549700708446258642698168848441 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66383846431353463793694584775363293073964772623327438787955619076780951733917701516073095376134389863256829624976712617172085472102347049269365070338665322984840010091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082F00AtanShifted.lo) = N3.frac (66383846431353463793694584775363293073964772623327438787955619076780951733917701516073095376134389863256829624976712617172085472102347049269365070338665322984840010091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G019082F00AtanPositive.lo = N3.frac (66383846431313496500449076242728270449544712900377552946252778802460720625364859978893883873928509863053879311608509405255806337694533550314094666008708839844122289813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_552f598aab55b219
  have hBridge46 : q11EdgeS002G019082F00AtanPositive.hi = N3.frac (66383846431353463793694584775363293073964772623327438787955619076780951733917701516073095376134389863256829624976712617172085472102347049269365070338665322984840010091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_561c10bae6b9d8f3
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66383846431313496500449076242728270449544712900377552946252778802460720625364859978893883873928509863053879311608509405255806337694533550314094666008708839844122289813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66383846431313496500449076242728270449544712900377552946252778802460720625364859978893883873928509863053879311608509405255806337694533550314094666008708839844122289813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082F00AtanShifted.hi) = q11EdgeS002G019082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66383846431353463793694584775363293073964772623327438787955619076780951733917701516073095376134389863256829624976712617172085472102347049269365070338665322984840010091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66383846431353463793694584775363293073964772623327438787955619076780951733917701516073095376134389863256829624976712617172085472102347049269365070338665322984840010091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082F00AtanShifted.lo) = q11EdgeS002G019082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G019082F00AtanValue_exact : atanI q11EdgeS002G019082F00AtanArgument = q11EdgeS002G019082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G019082F00AtanArgument q11EdgeS002G019082F00AtanMagnitude q11EdgeS002G019082F00AtanPositive q11EdgeS002G019082F00AtanValue
    q11EdgeS002G019082F00AtanMagnitude_exact q11EdgeS002G019082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F00AtanArgument = N3.frac (3635556491582094253221) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (0 : Int) * 218878331675000000000 ≤ (3635556491582094253221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3635556491582094253221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G019082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082F00AtanPositive.lo = N3.frac (66383846431313496500449076242728270449544712900377552946252778802460720625364859978893883873928509863053879311608509405255806337694533550314094666008708839844122289813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_552f598aab55b219
  have hBridge10 : q11EdgeS002G019082F00AtanPositive.hi = N3.frac (66383846431353463793694584775363293073964772623327438787955619076780951733917701516073095376134389863256829624976712617172085472102347049269365070338665322984840010091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_561c10bae6b9d8f3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1660992638727 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (66383846431313496500449076242728270449544712900377552946252778802460720625364859978893883873928509863053879311608509405255806337694533550314094666008708839844122289813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3314683056851079145783341321201126253411426346764439574347751882241314510227855385369747552289639809571217142650227661954437597679974054957343517851384978296052645888 rfl
  have hInt13 : (66383846431313496500449076242728270449544712900377552946252778802460720625364859978893883873928509863053879311608509405255806337694533550314094666008708839844122289813 : Int) * 1099511627776 < ((1660992638727 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40628805520956380248774173433809241322352824695842943391418099757235207357002251601604998826615046390708284142463447753147266797468007448674481787748615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G019082F00AtanPositive.lo) = N3.frac (1660992638727) 1099511627776 := root129_rdn_cert (1660992638727 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1660992638729 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (66383846431353463793694584775363293073964772623327438787955619076780951733917701516073095376134389863256829624976712617172085472102347049269365070338665322984840010091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3315698133213436469656770848878112645411741588222830308949578296212546897098610616964334875054063018414122631956103552772043251867430230393649589546226466087675887615 rfl
  have hInt17 : (66383846431353463793694584775363293073964772623327438787955619076780951733917701516073095376134389863256829624976712617172085472102347049269365070338665322984840010091 : Int) * 1099511627776 ≤ (1660992638729 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40627790444594022924900743906132254930352509454384552656816273343263974970131496370010411503850623181865378653157571862329661143280551273238175716053773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G019082F00AtanPositive.hi) = N3.frac (1660992638729) 1099511627776 := root129_rup_cert (1660992638729 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G019082F00AtanValue.lo = N3.frac (1660992638727) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G019082F00AtanValue.hi = N3.frac (1660992638729) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1660992638727 : Int) * 1099511627776 = (1660992638727 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G019082F00AtanPositive.lo) = q11EdgeS002G019082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1660992638729 : Int) * 1099511627776 = (1660992638729 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G019082F00AtanPositive.hi) = q11EdgeS002G019082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G019082F00 : EV := ⟨⟨((122837347197 : Rat) / 274877906944), ((61418673599 : Rat) / 137438953472)⟩, ⟨((2338876637221 : Rat) / 2199023255552), ((2338876637223 : Rat) / 2199023255552)⟩, ⟨((1660992638727 : Rat) / 1099511627776), ((1660992638729 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G019082F00AtU_exact : edge q11EdgeS002G019082F00U q11EdgeS002G019082Y = q11EdgeS002G019082F00 := by
  refine q11Edge082_exact q11EdgeS002G019082F00U q11EdgeS002G019082Y q11EdgeS002G019082F00LogArgument q11EdgeS002G019082F00AtanArgument q11EdgeS002G019082F00LogValue q11EdgeS002G019082F00AtanValue q11EdgeS002G019082F00
    q11EdgeS002G019082F00LogArgument_exact q11EdgeS002G019082F00AtanArgument_exact q11EdgeS002G019082F00LogValue_exact q11EdgeS002G019082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082F00U = N3.frac (3635556491582094253221) (1257308437913362645000) := rfl
  have hBridge5 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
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
  have hInt17 : 0 < (1257308437913362645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257308437913362644999 rfl
  have hInt18 : (0 : Int) * 1257308437913362645000 ≤ (3635556491582094253221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3635556491582094253221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G019082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251461687582672529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251461687582672528 rfl
  have hInt22 : (0 : Int) * 251461687582672529 ≤ (43775666335000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43775666335000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G019082F00LogValue.lo = N3.frac (2338876637221) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G019082F00LogValue.hi = N3.frac (2338876637223) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2338876637221 : Int) * (2199023255552 : Int) = (2338876637221 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F00LogValue.lo) = N3.frac (2338876637221) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2338876637223 : Int) * (2199023255552 : Int) = (2338876637223 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F00LogValue.hi) = N3.frac (2338876637223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G019082F00AtanValue.lo = N3.frac (1660992638727) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G019082F00AtanValue.hi = N3.frac (1660992638729) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2338876637221 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (139853381669 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F00LogValue.lo) - (1 : Rat)) = N3.frac (139853381669) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3635556491582094253221 : Int) * (139853381669 : Int) * (2764850494373242389331485655040000 : Int) = (508444869596441213242048045605849 : Int) * 1257308437913362645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F00LogValue.lo) - (1 : Rat))) = N3.frac (508444869596441213242048045605849) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4320078897458191233330446336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43775666335000000 : Int) * (1660992638727 : Int) * (4320078897458191233330446336 : Int) = (1136110305278192986805390625 : Int) * 251461687582672529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G019082Y * q11EdgeS002G019082F00AtanValue.lo) = N3.frac (1136110305278192986805390625) (4320078897458191233330446336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4320078897458191233330446336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((508444869596441213242048045605849 : Int) * 4320078897458191233330446336 + (1136110305278192986805390625 : Int) * 2764850494373242389331485655040000) * (2764850494373242389331485655040000 : Int) = (1235555464974484724797498045605849 : Int) * 2764850494373242389331485655040000 * 4320078897458191233330446336 := rfl
  have hBridge57 : ((q11EdgeS002G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F00AtanValue.lo)) = N3.frac (1235555464974484724797498045605849) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2338876637223 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (139853381671 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F00LogValue.hi) - (1 : Rat)) = N3.frac (139853381671) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3635556491582094253221 : Int) * (139853381671 : Int) * (2764850494373242389331485655040000 : Int) = (508444869603712326225212234112291 : Int) * 1257308437913362645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F00LogValue.hi) - (1 : Rat))) = N3.frac (508444869603712326225212234112291) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4320078897458191233330446336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43775666335000000 : Int) * (1660992638729 : Int) * (4320078897458191233330446336 : Int) = (1136110305279560976378359375 : Int) * 251461687582672529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G019082Y * q11EdgeS002G019082F00AtanValue.hi) = N3.frac (1136110305279560976378359375) (4320078897458191233330446336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4320078897458191233330446336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((508444869603712326225212234112291 : Int) * 4320078897458191233330446336 + (1136110305279560976378359375 : Int) * 2764850494373242389331485655040000) * (2764850494373242389331485655040000 : Int) = (1235555464982631351107362234112291 : Int) * 2764850494373242389331485655040000 * 4320078897458191233330446336 := rfl
  have hBridge77 : ((q11EdgeS002G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F00AtanValue.hi)) = N3.frac (1235555464982631351107362234112291) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2764850494373242389331485655040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (491349388788 : Int) * 2764850494373242389331485655040000 ≤ (1235555464974484724797498045605849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1135972929146259568371906404941824 rfl
  have hInt80 : (1235555464974484724797498045605849 : Int) * 1099511627776 < ((491349388788 : Int)+1) * 2764850494373242389331485655040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1628877565226982820959579250098175 rfl
  have hBridge81 : (rdn ((q11EdgeS002G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F00AtanValue.lo))) = N3.frac (491349388788) 1099511627776 := root129_rdn_cert (491349388788 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2764850494373242389331485655040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((491349388792 : Int)-1) * 2764850494373242389331485655040000 < (1235555464982631351107362234112291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1798731800868094470584803121954815 rfl
  have hInt84 : (1235555464982631351107362234112291 : Int) * 1099511627776 ≤ (491349388792 : Int) * 2764850494373242389331485655040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 966118693505147918746682533085184 rfl
  have hBridge85 : (rup ((q11EdgeS002G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F00AtanValue.hi))) = N3.frac (491349388792) 1099511627776 := root129_rup_cert (491349388792 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G019082F00.g.lo = N3.frac (122837347197) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (491349388788 : Int) * 274877906944 = (122837347197 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F00AtanValue.lo))) = q11EdgeS002G019082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G019082F00.g.hi = N3.frac (61418673599) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (491349388792 : Int) * 137438953472 = (61418673599 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082F00AtanValue.hi))) = q11EdgeS002G019082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G019082F00.l.lo = N3.frac (2338876637221) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2338876637221 : Int) * 2199023255552 = (2338876637221 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F00LogValue.lo) = q11EdgeS002G019082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G019082F00.l.hi = N3.frac (2338876637223) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2338876637223 : Int) * 2199023255552 = (2338876637223 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082F00LogValue.hi) = q11EdgeS002G019082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G019082F00.a.lo = N3.frac (1660992638727) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1660992638727 : Int) * 1099511627776 = (1660992638727 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G019082F00AtanValue.lo = q11EdgeS002G019082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G019082F00.a.hi = N3.frac (1660992638729) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1660992638729 : Int) * 1099511627776 = (1660992638729 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G019082F00AtanValue.hi = q11EdgeS002G019082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G019082F00_exact : edge (q11EdgeS002G019082X + frequencyEdge 0) q11EdgeS002G019082Y = q11EdgeS002G019082F00 := by
  rw [q11EdgeS002G019082F00U_exact]
  exact q11EdgeS002G019082F00AtU_exact

end Li2Lean.P0.Q11Data
end
