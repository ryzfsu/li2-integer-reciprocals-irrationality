/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G010.Coordinates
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
def q11EdgeS004G010082P08U : Rat := ((79129706609327024479 : Rat) / 86133886866642605000)
def q11EdgeS004G010082P08LogArgument : Rat := ((9542713875684460862324631608431865221441 : Rat) / 7419046466755587434695464801186025000000)
def q11EdgeS004G010082P08AtanArgument : Rat := ((79129706609327024479 : Rat) / 57281789493750000000)
theorem q11EdgeS004G010082P08U_exact : q11EdgeS004G010082X - pinnedEdge 8 = q11EdgeS004G010082P08U := by
  have hBridge1 : q11EdgeS004G010082X = N3.frac (186797065192630280729) (86133886866642605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186797065192630280729 : Int) * 32 - (40 : Int) * 86133886866642605000) * (86133886866642605000 : Int) = (79129706609327024479 : Int) * 86133886866642605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G010082X - pinnedEdge 8) = N3.frac (79129706609327024479) (86133886866642605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G010082P08U = N3.frac (79129706609327024479) (86133886866642605000) := rfl
  have hInt9 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79129706609327024479 : Int) * 86133886866642605000 = (79129706609327024479 : Int) * 86133886866642605000 := rfl
  have hBridge12 : (q11EdgeS004G010082X - pinnedEdge 8) = q11EdgeS004G010082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G010082P08LogArgument_exact : q11EdgeS004G010082P08U ^ 2 + q11EdgeS004G010082Y ^ 2 = q11EdgeS004G010082P08LogArgument := by
  have hBridge1 : q11EdgeS004G010082P08U = N3.frac (79129706609327024479) (86133886866642605000) := rfl
  have hInt2 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79129706609327024479 : Int) * (79129706609327024479 : Int) * (7419046466755587434695464801186025000000 : Int) = (6261510468078172981035569108431865221441 : Int) * 86133886866642605000 * 86133886866642605000 := rfl
  have hBridge6 : (q11EdgeS004G010082P08U * q11EdgeS004G010082P08U) = N3.frac (6261510468078172981035569108431865221441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P08U ^ 2) = (q11EdgeS004G010082P08U * q11EdgeS004G010082P08U) := pow_two q11EdgeS004G010082P08U
  have hBridge8 : (q11EdgeS004G010082P08U ^ 2) = N3.frac (6261510468078172981035569108431865221441) (7419046466755587434695464801186025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt10 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11456357898750000 : Int) * (11456357898750000 : Int) * (296761858670223497387818592047441 : Int) = (131248136304251515251562500000000 : Int) * 17226777373328521 * 17226777373328521 := rfl
  have hBridge14 : (q11EdgeS004G010082Y * q11EdgeS004G010082Y) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G010082Y ^ 2) = (q11EdgeS004G010082Y * q11EdgeS004G010082Y) := pow_two q11EdgeS004G010082Y
  have hBridge16 : (q11EdgeS004G010082Y ^ 2) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := hBridge15.trans hBridge14
  have hInt17 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6261510468078172981035569108431865221441 : Int) * 296761858670223497387818592047441 + (131248136304251515251562500000000 : Int) * 7419046466755587434695464801186025000000) * (7419046466755587434695464801186025000000 : Int) = (9542713875684460862324631608431865221441 : Int) * 7419046466755587434695464801186025000000 * 296761858670223497387818592047441 := rfl
  have hBridge21 : ((q11EdgeS004G010082P08U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = N3.frac (9542713875684460862324631608431865221441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G010082P08LogArgument = N3.frac (9542713875684460862324631608431865221441) (7419046466755587434695464801186025000000) := rfl
  have hInt23 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9542713875684460862324631608431865221441 : Int) * 7419046466755587434695464801186025000000 = (9542713875684460862324631608431865221441 : Int) * 7419046466755587434695464801186025000000 := rfl
  have hBridge26 : ((q11EdgeS004G010082P08U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = q11EdgeS004G010082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G010082P08AtanArgument_exact : q11EdgeS004G010082P08U / q11EdgeS004G010082Y = q11EdgeS004G010082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G010082P08U = N3.frac (79129706609327024479) (86133886866642605000) := rfl
  have hBridge2 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11456357898750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79129706609327024479 : Int) * 17226777373328521 * (57281789493750000000 : Int) = (79129706609327024479 : Int) * 86133886866642605000 * (11456357898750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G010082P08U / q11EdgeS004G010082Y) = N3.frac (79129706609327024479) (57281789493750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G010082P08AtanArgument = N3.frac (79129706609327024479) (57281789493750000000) := rfl
  have hInt10 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79129706609327024479 : Int) * 57281789493750000000 = (79129706609327024479 : Int) * 57281789493750000000 := rfl
  have hBridge13 : (q11EdgeS004G010082P08U / q11EdgeS004G010082Y) = q11EdgeS004G010082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G010082P08LogK : Int := 0
def q11EdgeS004G010082P08LogDown : Rat := ((707120848607 : Rat) / 549755813888)
def q11EdgeS004G010082P08LogUp : Rat := ((1414241697215 : Rat) / 1099511627776)
def q11EdgeS004G010082P08LogY : Rat := ((157365034719 : Rat) / 1256876662495)
theorem q11EdgeS004G010082P08LogK_exact : logRed q11EdgeS004G010082P08LogArgument = q11EdgeS004G010082P08LogK := by
  have hBridge1 : q11EdgeS004G010082P08LogArgument = N3.frac (9542713875684460862324631608431865221441) (7419046466755587434695464801186025000000) := rfl
  have hInt2 : (7419046466755587434695464801186025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2139512068956818112314462782523960971839 : Int) * 9542713875684460862324631608431865221441 + (2751937408549082394295195176639329635972 : Int) * 7419046466755587434695464801186025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G010082P08LogArgument.num = (9542713875684460862324631608431865221441 : Int) ∧ q11EdgeS004G010082P08LogArgument.den = (7419046466755587434695464801186025000000 : Nat) := N3.canonical hInt2 (-2139512068956818112314462782523960971839) (2751937408549082394295195176639329635972) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 9542713875684460862324631608431865221441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9542713875684460862324631608431865221441 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9542713875684460862324631608431865221441 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7419046466755587434695464801186025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7419046466755587434695464801186025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7419046466755587434695464801186025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9542713875684460862324631608431865221441 : Int) * 1 * (7419046466755587434695464801186025000000 : Int) = (9542713875684460862324631608431865221441 : Int) * 7419046466755587434695464801186025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G010082P08LogArgument / pow2z (0 : Int)) = N3.frac (9542713875684460862324631608431865221441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (7419046466755587434695464801186025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7419046466755587434695464801186024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (9542713875684460862324631608431865221441 : Int) * 3 ≤ (4 : Int) * 7419046466755587434695464801186025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1048044239968967151807964379448504335677 rfl
  have hBridge42 : (q11EdgeS004G010082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (7419046466755587434695464801186025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7419046466755587434695464801186024999999 rfl
  have hInt45 : (2 : Int) * 7419046466755587434695464801186025000000 ≤ (9542713875684460862324631608431865221441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13790048693542207717582965222923545664323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G010082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 132 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G010082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G010082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9542713875684460862324631608431865221441 : Int) - (Nat.log2 7419046466755587434695464801186025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G010082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G010082P08LogDown_exact : rdn (q11EdgeS004G010082P08LogArgument / pow2z q11EdgeS004G010082P08LogK) = q11EdgeS004G010082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G010082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G010082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P08LogArgument = N3.frac (9542713875684460862324631608431865221441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9542713875684460862324631608431865221441 : Int) * 1 * (7419046466755587434695464801186025000000 : Int) = (9542713875684460862324631608431865221441 : Int) * 7419046466755587434695464801186025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P08LogArgument / pow2z q11EdgeS004G010082P08LogK) = N3.frac (9542713875684460862324631608431865221441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7419046466755587434695464801186025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1414241697214 : Int) * 7419046466755587434695464801186025000000 ≤ (9542713875684460862324631608431865221441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 491267122233801468540100276202256345216 rfl
  have hInt18 : (9542713875684460862324631608431865221441 : Int) * 1099511627776 < ((1414241697214 : Int)+1) * 7419046466755587434695464801186025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6927779344521785966155364524983768654783 rfl
  have hBridge19 : (rdn (q11EdgeS004G010082P08LogArgument / pow2z q11EdgeS004G010082P08LogK)) = N3.frac (1414241697214) 1099511627776 := root129_rdn_cert (1414241697214 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082P08LogDown = N3.frac (707120848607) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1414241697214 : Int) * 549755813888 = (707120848607 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G010082P08LogArgument / pow2z q11EdgeS004G010082P08LogK)) = q11EdgeS004G010082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082P08LogUp_exact : rup (q11EdgeS004G010082P08LogArgument / pow2z q11EdgeS004G010082P08LogK) = q11EdgeS004G010082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G010082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G010082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P08LogArgument = N3.frac (9542713875684460862324631608431865221441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9542713875684460862324631608431865221441 : Int) * 1 * (7419046466755587434695464801186025000000 : Int) = (9542713875684460862324631608431865221441 : Int) * 7419046466755587434695464801186025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P08LogArgument / pow2z q11EdgeS004G010082P08LogK) = N3.frac (9542713875684460862324631608431865221441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7419046466755587434695464801186025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1414241697215 : Int)-1) * 7419046466755587434695464801186025000000 < (9542713875684460862324631608431865221441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 491267122233801468540100276202256345215 rfl
  have hInt18 : (9542713875684460862324631608431865221441 : Int) * 1099511627776 ≤ (1414241697215 : Int) * 7419046466755587434695464801186025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6927779344521785966155364524983768654784 rfl
  have hBridge19 : (rup (q11EdgeS004G010082P08LogArgument / pow2z q11EdgeS004G010082P08LogK)) = N3.frac (1414241697215) 1099511627776 := root129_rup_cert (1414241697215 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082P08LogUp = N3.frac (1414241697215) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1414241697215 : Int) * 1099511627776 = (1414241697215 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G010082P08LogArgument / pow2z q11EdgeS004G010082P08LogK)) = q11EdgeS004G010082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082P08LogY_exact : logCoordinate q11EdgeS004G010082P08LogDown = q11EdgeS004G010082P08LogY := by
  have hBridge1 : q11EdgeS004G010082P08LogDown = N3.frac (707120848607) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((707120848607 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (157365034719 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G010082P08LogDown - (1 : Rat)) = N3.frac (157365034719) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((707120848607 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1256876662495 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G010082P08LogDown + (1 : Rat)) = N3.frac (1256876662495) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (157365034719 : Int) * 549755813888 * (1256876662495 : Int) = (157365034719 : Int) * 549755813888 * (1256876662495 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G010082P08LogDown - (1 : Rat)) / (q11EdgeS004G010082P08LogDown + (1 : Rat))) = N3.frac (157365034719) (1256876662495) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G010082P08LogDown = ((q11EdgeS004G010082P08LogDown - (1 : Rat)) / (q11EdgeS004G010082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G010082P08LogDown = N3.frac (157365034719) (1256876662495) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G010082P08LogY = N3.frac (157365034719) (1256876662495) := rfl
  have hInt23 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157365034719 : Int) * 1256876662495 = (157365034719 : Int) * 1256876662495 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G010082P08LogDown = q11EdgeS004G010082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G010082P08LogH0 : Rat := ((761556669714956723035065336118517468382443206922892804735380292918271775427082875993410380581180787711824633045022149099932 : Rat) / 757560547212708453985756834831255416911284566736082068133096035047807187857819065851896021723097141180885189455323017578125)
def q11EdgeS004G010082P08LogH1 : Rat := ((484109454208998899887929391656432546457245007363603366504263069283365297695981107380581944835450861 : Rat) / 1438643802020321036952754687274794115869349042307639451790133890393999240058576392592269742277734375)
def q11EdgeS004G010082P08LogH2 : Rat := ((61400493832046509855960164268905557645973295190209834479270325739927226592 : Rat) / 303561506543971151098559892965335580721971465029091347440883704142735578125)
def q11EdgeS004G010082P08LogH3 : Rat := ((27790314789310101262429090024040165932684906161847 : Rat) / 192159285277921382265101255936123973220865681298125)
def q11EdgeS004G010082P08LogH4 : Rat := ((17600002179339280214555924 : Rat) / 156394155527732443822877475)
def q11EdgeS004G010082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082P08LogP1 : Rat := ((24763754152112075408961 : Rat) / 1579738944724570139625025)
def q11EdgeS004G010082P08LogP2 : Rat := ((613243519706248054852002684409437775399099521 : Rat) / 2495575133479498470975340986183428223647606250625)
def q11EdgeS004G010082P08LogP3 : Rat := ((15186211757381423606946966034893809339710151777670897335807214207681 : Rat) / 3942357227843781183098180428121241308077551493884303213517970183671890625)
def q11EdgeS004G010082P08LogP4 : Rat := ((376067614461707446387480615751617508854342549838803041426847486073992192922891977662429441 : Rat) / 6227895246841216610185085226297810025408437412587183773983263594779217489431066634598570312890625)
def q11EdgeS004G010082P08LogP5 : Rat := ((9312845949100990952175074039066850557688444712503024227698289813030230903676568655013232652306131888404881620801 : Rat) / 9838448665100109792022816036769550868977721645923143741988260195426067374776870985089558723676586249102405057861337890625)
def q11EdgeS004G010082P08LogP6 : Rat := ((230621027540029786377576208917104512918919609638740415895197932270995261256955002450882807738971747698919836345340233637352064599397761 : Rat) / 15542180511932103220099410407658024490805751529941216092901384137712136048207111536221239508138160438000562444789705396117248359425905761962890625)
theorem q11EdgeS004G010082P08LogH6_exact : hsum (q11EdgeS004G010082P08LogY ^ 2) 6 0 = q11EdgeS004G010082P08LogH6 := by
  have hBridge1 : q11EdgeS004G010082P08LogY = N3.frac (157365034719) (1256876662495) := rfl
  have hInt2 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157365034719 : Int) * (157365034719 : Int) * (1579738944724570139625025 : Int) = (24763754152112075408961 : Int) * 1256876662495 * 1256876662495 := rfl
  have hBridge6 : (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) = N3.frac (24763754152112075408961) (1579738944724570139625025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P08LogY ^ 2) = (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) := pow_two q11EdgeS004G010082P08LogY
  have hBridge8 : (q11EdgeS004G010082P08LogY ^ 2) = N3.frac (24763754152112075408961) (1579738944724570139625025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G010082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G010082P08LogH5_exact : hsum (q11EdgeS004G010082P08LogY ^ 2) 5 1 = q11EdgeS004G010082P08LogH5 := by
  have hBridge1 : q11EdgeS004G010082P08LogY = N3.frac (157365034719) (1256876662495) := rfl
  have hInt2 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157365034719 : Int) * (157365034719 : Int) * (1579738944724570139625025 : Int) = (24763754152112075408961 : Int) * 1256876662495 * 1256876662495 := rfl
  have hBridge6 : (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) = N3.frac (24763754152112075408961) (1579738944724570139625025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P08LogY ^ 2) = (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) := pow_two q11EdgeS004G010082P08LogY
  have hBridge8 : (q11EdgeS004G010082P08LogY ^ 2) = N3.frac (24763754152112075408961) (1579738944724570139625025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24763754152112075408961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1579738944724570139625025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G010082P08LogY ^ 2) * q11EdgeS004G010082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082P08LogY ^ 2) * q11EdgeS004G010082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082P08LogY ^ 2) * q11EdgeS004G010082P08LogH6)) = q11EdgeS004G010082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P08LogY ^ 2) 5 0 q11EdgeS004G010082P08LogH6 q11EdgeS004G010082P08LogH5 q11EdgeS004G010082P08LogH6_exact hBridge32
theorem q11EdgeS004G010082P08LogH4_exact : hsum (q11EdgeS004G010082P08LogY ^ 2) 4 2 = q11EdgeS004G010082P08LogH4 := by
  have hBridge1 : q11EdgeS004G010082P08LogY = N3.frac (157365034719) (1256876662495) := rfl
  have hInt2 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157365034719 : Int) * (157365034719 : Int) * (1579738944724570139625025 : Int) = (24763754152112075408961 : Int) * 1256876662495 * 1256876662495 := rfl
  have hBridge6 : (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) = N3.frac (24763754152112075408961) (1579738944724570139625025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P08LogY ^ 2) = (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) := pow_two q11EdgeS004G010082P08LogY
  have hBridge8 : (q11EdgeS004G010082P08LogY ^ 2) = N3.frac (24763754152112075408961) (1579738944724570139625025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P08LogH4 = N3.frac (17600002179339280214555924) (156394155527732443822877475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17377128391970271535875275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24763754152112075408961 : Int) * (1 : Int) * (17377128391970271535875275 : Int) = (24763754152112075408961 : Int) * 1579738944724570139625025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G010082P08LogY ^ 2) * q11EdgeS004G010082P08LogH5) = N3.frac (24763754152112075408961) (17377128391970271535875275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17377128391970271535875275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (156394155527732443822877475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17377128391970271535875275 + (24763754152112075408961 : Int) * 9) * (156394155527732443822877475 : Int) = (17600002179339280214555924 : Int) * 9 * 17377128391970271535875275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082P08LogY ^ 2) * q11EdgeS004G010082P08LogH5)) = N3.frac (17600002179339280214555924) (156394155527732443822877475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156394155527732443822877475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (156394155527732443822877475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17600002179339280214555924 : Int) * 156394155527732443822877475 = (17600002179339280214555924 : Int) * 156394155527732443822877475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082P08LogY ^ 2) * q11EdgeS004G010082P08LogH5)) = q11EdgeS004G010082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P08LogY ^ 2) 4 1 q11EdgeS004G010082P08LogH5 q11EdgeS004G010082P08LogH4 q11EdgeS004G010082P08LogH5_exact hBridge32
theorem q11EdgeS004G010082P08LogH3_exact : hsum (q11EdgeS004G010082P08LogY ^ 2) 3 3 = q11EdgeS004G010082P08LogH3 := by
  have hBridge1 : q11EdgeS004G010082P08LogY = N3.frac (157365034719) (1256876662495) := rfl
  have hInt2 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157365034719 : Int) * (157365034719 : Int) * (1579738944724570139625025 : Int) = (24763754152112075408961 : Int) * 1256876662495 * 1256876662495 := rfl
  have hBridge6 : (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) = N3.frac (24763754152112075408961) (1579738944724570139625025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P08LogY ^ 2) = (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) := pow_two q11EdgeS004G010082P08LogY
  have hBridge8 : (q11EdgeS004G010082P08LogY ^ 2) = N3.frac (24763754152112075408961) (1579738944724570139625025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P08LogH3 = N3.frac (27790314789310101262429090024040165932684906161847) (192159285277921382265101255936123973220865681298125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P08LogH4 = N3.frac (17600002179339280214555924) (156394155527732443822877475) := rfl
  have hInt19 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156394155527732443822877475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27451326468274483180728750848017710460123668756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24763754152112075408961 : Int) * (17600002179339280214555924 : Int) * (27451326468274483180728750848017710460123668756875 : Int) = (48426903005088297385762739431779353223033914996 : Int) * 1579738944724570139625025 * 156394155527732443822877475 := rfl
  have hBridge23 : ((q11EdgeS004G010082P08LogY ^ 2) * q11EdgeS004G010082P08LogH4) = N3.frac (48426903005088297385762739431779353223033914996) (27451326468274483180728750848017710460123668756875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27451326468274483180728750848017710460123668756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (192159285277921382265101255936123973220865681298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27451326468274483180728750848017710460123668756875 + (48426903005088297385762739431779353223033914996 : Int) * 7) * (192159285277921382265101255936123973220865681298125 : Int) = (27790314789310101262429090024040165932684906161847 : Int) * 7 * 27451326468274483180728750848017710460123668756875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082P08LogY ^ 2) * q11EdgeS004G010082P08LogH4)) = N3.frac (27790314789310101262429090024040165932684906161847) (192159285277921382265101255936123973220865681298125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (192159285277921382265101255936123973220865681298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (192159285277921382265101255936123973220865681298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27790314789310101262429090024040165932684906161847 : Int) * 192159285277921382265101255936123973220865681298125 = (27790314789310101262429090024040165932684906161847 : Int) * 192159285277921382265101255936123973220865681298125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082P08LogY ^ 2) * q11EdgeS004G010082P08LogH4)) = q11EdgeS004G010082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P08LogY ^ 2) 3 2 q11EdgeS004G010082P08LogH4 q11EdgeS004G010082P08LogH3 q11EdgeS004G010082P08LogH4_exact hBridge32
theorem q11EdgeS004G010082P08LogH2_exact : hsum (q11EdgeS004G010082P08LogY ^ 2) 2 4 = q11EdgeS004G010082P08LogH2 := by
  have hBridge1 : q11EdgeS004G010082P08LogY = N3.frac (157365034719) (1256876662495) := rfl
  have hInt2 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157365034719 : Int) * (157365034719 : Int) * (1579738944724570139625025 : Int) = (24763754152112075408961 : Int) * 1256876662495 * 1256876662495 := rfl
  have hBridge6 : (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) = N3.frac (24763754152112075408961) (1579738944724570139625025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P08LogY ^ 2) = (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) := pow_two q11EdgeS004G010082P08LogY
  have hBridge8 : (q11EdgeS004G010082P08LogY ^ 2) = N3.frac (24763754152112075408961) (1579738944724570139625025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P08LogH2 = N3.frac (61400493832046509855960164268905557645973295190209834479270325739927226592) (303561506543971151098559892965335580721971465029091347440883704142735578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P08LogH3 = N3.frac (27790314789310101262429090024040165932684906161847) (192159285277921382265101255936123973220865681298125) := rfl
  have hInt19 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (192159285277921382265101255936123973220865681298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (303561506543971151098559892965335580721971465029091347440883704142735578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24763754152112075408961 : Int) * (27790314789310101262429090024040165932684906161847 : Int) * (303561506543971151098559892965335580721971465029091347440883704142735578125 : Int) = (688192523252279636248185675838441501579002184391564991093584911380110967 : Int) * 1579738944724570139625025 * 192159285277921382265101255936123973220865681298125 := rfl
  have hBridge23 : ((q11EdgeS004G010082P08LogY ^ 2) * q11EdgeS004G010082P08LogH3) = N3.frac (688192523252279636248185675838441501579002184391564991093584911380110967) (303561506543971151098559892965335580721971465029091347440883704142735578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (303561506543971151098559892965335580721971465029091347440883704142735578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (303561506543971151098559892965335580721971465029091347440883704142735578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 303561506543971151098559892965335580721971465029091347440883704142735578125 + (688192523252279636248185675838441501579002184391564991093584911380110967 : Int) * 5) * (303561506543971151098559892965335580721971465029091347440883704142735578125 : Int) = (61400493832046509855960164268905557645973295190209834479270325739927226592 : Int) * 5 * 303561506543971151098559892965335580721971465029091347440883704142735578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082P08LogY ^ 2) * q11EdgeS004G010082P08LogH3)) = N3.frac (61400493832046509855960164268905557645973295190209834479270325739927226592) (303561506543971151098559892965335580721971465029091347440883704142735578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (303561506543971151098559892965335580721971465029091347440883704142735578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (303561506543971151098559892965335580721971465029091347440883704142735578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61400493832046509855960164268905557645973295190209834479270325739927226592 : Int) * 303561506543971151098559892965335580721971465029091347440883704142735578125 = (61400493832046509855960164268905557645973295190209834479270325739927226592 : Int) * 303561506543971151098559892965335580721971465029091347440883704142735578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082P08LogY ^ 2) * q11EdgeS004G010082P08LogH3)) = q11EdgeS004G010082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P08LogY ^ 2) 2 3 q11EdgeS004G010082P08LogH3 q11EdgeS004G010082P08LogH2 q11EdgeS004G010082P08LogH3_exact hBridge32
theorem q11EdgeS004G010082P08LogH1_exact : hsum (q11EdgeS004G010082P08LogY ^ 2) 1 5 = q11EdgeS004G010082P08LogH1 := by
  have hBridge1 : q11EdgeS004G010082P08LogY = N3.frac (157365034719) (1256876662495) := rfl
  have hInt2 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157365034719 : Int) * (157365034719 : Int) * (1579738944724570139625025 : Int) = (24763754152112075408961 : Int) * 1256876662495 * 1256876662495 := rfl
  have hBridge6 : (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) = N3.frac (24763754152112075408961) (1579738944724570139625025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P08LogY ^ 2) = (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) := pow_two q11EdgeS004G010082P08LogY
  have hBridge8 : (q11EdgeS004G010082P08LogY ^ 2) = N3.frac (24763754152112075408961) (1579738944724570139625025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P08LogH1 = N3.frac (484109454208998899887929391656432546457245007363603366504263069283365297695981107380581944835450861) (1438643802020321036952754687274794115869349042307639451790133890393999240058576392592269742277734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P08LogH2 = N3.frac (61400493832046509855960164268905557645973295190209834479270325739927226592) (303561506543971151098559892965335580721971465029091347440883704142735578125) := rfl
  have hInt19 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (303561506543971151098559892965335580721971465029091347440883704142735578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (479547934006773678984251562424931371956449680769213150596711296797999746686192130864089914092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24763754152112075408961 : Int) * (61400493832046509855960164268905557645973295190209834479270325739927226592 : Int) * (479547934006773678984251562424931371956449680769213150596711296797999746686192130864089914092578125 : Int) = (1520506734075073634559276410500391500265108864796738635850590828455183669929658838830676914290912 : Int) * 1579738944724570139625025 * 303561506543971151098559892965335580721971465029091347440883704142735578125 := rfl
  have hBridge23 : ((q11EdgeS004G010082P08LogY ^ 2) * q11EdgeS004G010082P08LogH2) = N3.frac (1520506734075073634559276410500391500265108864796738635850590828455183669929658838830676914290912) (479547934006773678984251562424931371956449680769213150596711296797999746686192130864089914092578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (479547934006773678984251562424931371956449680769213150596711296797999746686192130864089914092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1438643802020321036952754687274794115869349042307639451790133890393999240058576392592269742277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 479547934006773678984251562424931371956449680769213150596711296797999746686192130864089914092578125 + (1520506734075073634559276410500391500265108864796738635850590828455183669929658838830676914290912 : Int) * 3) * (1438643802020321036952754687274794115869349042307639451790133890393999240058576392592269742277734375 : Int) = (484109454208998899887929391656432546457245007363603366504263069283365297695981107380581944835450861 : Int) * 3 * 479547934006773678984251562424931371956449680769213150596711296797999746686192130864089914092578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082P08LogY ^ 2) * q11EdgeS004G010082P08LogH2)) = N3.frac (484109454208998899887929391656432546457245007363603366504263069283365297695981107380581944835450861) (1438643802020321036952754687274794115869349042307639451790133890393999240058576392592269742277734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1438643802020321036952754687274794115869349042307639451790133890393999240058576392592269742277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1438643802020321036952754687274794115869349042307639451790133890393999240058576392592269742277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (484109454208998899887929391656432546457245007363603366504263069283365297695981107380581944835450861 : Int) * 1438643802020321036952754687274794115869349042307639451790133890393999240058576392592269742277734375 = (484109454208998899887929391656432546457245007363603366504263069283365297695981107380581944835450861 : Int) * 1438643802020321036952754687274794115869349042307639451790133890393999240058576392592269742277734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082P08LogY ^ 2) * q11EdgeS004G010082P08LogH2)) = q11EdgeS004G010082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P08LogY ^ 2) 1 4 q11EdgeS004G010082P08LogH2 q11EdgeS004G010082P08LogH1 q11EdgeS004G010082P08LogH2_exact hBridge32
theorem q11EdgeS004G010082P08LogH0_exact : hsum (q11EdgeS004G010082P08LogY ^ 2) 0 6 = q11EdgeS004G010082P08LogH0 := by
  have hBridge1 : q11EdgeS004G010082P08LogY = N3.frac (157365034719) (1256876662495) := rfl
  have hInt2 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (157365034719 : Int) * (157365034719 : Int) * (1579738944724570139625025 : Int) = (24763754152112075408961 : Int) * 1256876662495 * 1256876662495 := rfl
  have hBridge6 : (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) = N3.frac (24763754152112075408961) (1579738944724570139625025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P08LogY ^ 2) = (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) := pow_two q11EdgeS004G010082P08LogY
  have hBridge8 : (q11EdgeS004G010082P08LogY ^ 2) = N3.frac (24763754152112075408961) (1579738944724570139625025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P08LogH0 = N3.frac (761556669714956723035065336118517468382443206922892804735380292918271775427082875993410380581180787711824633045022149099932) (757560547212708453985756834831255416911284566736082068133096035047807187857819065851896021723097141180885189455323017578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P08LogH1 = N3.frac (484109454208998899887929391656432546457245007363603366504263069283365297695981107380581944835450861) (1438643802020321036952754687274794115869349042307639451790133890393999240058576392592269742277734375) := rfl
  have hInt19 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1438643802020321036952754687274794115869349042307639451790133890393999240058576392592269742277734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (757560547212708453985756834831255416911284566736082068133096035047807187857819065851896021723097141180885189455323017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24763754152112075408961 : Int) * (484109454208998899887929391656432546457245007363603366504263069283365297695981107380581944835450861 : Int) * (757560547212708453985756834831255416911284566736082068133096035047807187857819065851896021723097141180885189455323017578125 : Int) = (3996122502248269049308501287262051471158640186810736602284257870464587569263810141514358858083646530939443589699131521807 : Int) * 1579738944724570139625025 * 1438643802020321036952754687274794115869349042307639451790133890393999240058576392592269742277734375 := rfl
  have hBridge23 : ((q11EdgeS004G010082P08LogY ^ 2) * q11EdgeS004G010082P08LogH1) = N3.frac (3996122502248269049308501287262051471158640186810736602284257870464587569263810141514358858083646530939443589699131521807) (757560547212708453985756834831255416911284566736082068133096035047807187857819065851896021723097141180885189455323017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (757560547212708453985756834831255416911284566736082068133096035047807187857819065851896021723097141180885189455323017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (757560547212708453985756834831255416911284566736082068133096035047807187857819065851896021723097141180885189455323017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 757560547212708453985756834831255416911284566736082068133096035047807187857819065851896021723097141180885189455323017578125 + (3996122502248269049308501287262051471158640186810736602284257870464587569263810141514358858083646530939443589699131521807 : Int) * 1) * (757560547212708453985756834831255416911284566736082068133096035047807187857819065851896021723097141180885189455323017578125 : Int) = (761556669714956723035065336118517468382443206922892804735380292918271775427082875993410380581180787711824633045022149099932 : Int) * 1 * 757560547212708453985756834831255416911284566736082068133096035047807187857819065851896021723097141180885189455323017578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082P08LogY ^ 2) * q11EdgeS004G010082P08LogH1)) = N3.frac (761556669714956723035065336118517468382443206922892804735380292918271775427082875993410380581180787711824633045022149099932) (757560547212708453985756834831255416911284566736082068133096035047807187857819065851896021723097141180885189455323017578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (757560547212708453985756834831255416911284566736082068133096035047807187857819065851896021723097141180885189455323017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (757560547212708453985756834831255416911284566736082068133096035047807187857819065851896021723097141180885189455323017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (761556669714956723035065336118517468382443206922892804735380292918271775427082875993410380581180787711824633045022149099932 : Int) * 757560547212708453985756834831255416911284566736082068133096035047807187857819065851896021723097141180885189455323017578125 = (761556669714956723035065336118517468382443206922892804735380292918271775427082875993410380581180787711824633045022149099932 : Int) * 757560547212708453985756834831255416911284566736082068133096035047807187857819065851896021723097141180885189455323017578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082P08LogY ^ 2) * q11EdgeS004G010082P08LogH1)) = q11EdgeS004G010082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P08LogY ^ 2) 0 5 q11EdgeS004G010082P08LogH1 q11EdgeS004G010082P08LogH0 q11EdgeS004G010082P08LogH1_exact hBridge32
theorem q11EdgeS004G010082P08LogP0_exact : (q11EdgeS004G010082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G010082P08LogP0 := by
  have hBridge1 : q11EdgeS004G010082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G010082P08LogP1_exact : (q11EdgeS004G010082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G010082P08LogP1 := by
  have hBridge1 : q11EdgeS004G010082P08LogP1 = N3.frac (24763754152112075408961) (1579738944724570139625025) := rfl
  have hBridge2 : q11EdgeS004G010082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082P08LogY = N3.frac (157365034719) (1256876662495) := rfl
  have hInt4 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (157365034719 : Int) * (157365034719 : Int) * (1579738944724570139625025 : Int) = (24763754152112075408961 : Int) * 1256876662495 * 1256876662495 := rfl
  have hBridge8 : (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) = N3.frac (24763754152112075408961) (1579738944724570139625025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P08LogY ^ 2) = (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) := pow_two q11EdgeS004G010082P08LogY
  have hBridge10 : (q11EdgeS004G010082P08LogY ^ 2) = N3.frac (24763754152112075408961) (1579738944724570139625025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24763754152112075408961 : Int) * (1579738944724570139625025 : Int) = (24763754152112075408961 : Int) * 1 * 1579738944724570139625025 := rfl
  have hBridge15 : (q11EdgeS004G010082P08LogP0 * (q11EdgeS004G010082P08LogY ^ 2)) = N3.frac (24763754152112075408961) (1579738944724570139625025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24763754152112075408961 : Int) * 1579738944724570139625025 = (24763754152112075408961 : Int) * 1579738944724570139625025 := rfl
  have hBridge19 : (q11EdgeS004G010082P08LogP0 * (q11EdgeS004G010082P08LogY ^ 2)) = q11EdgeS004G010082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P08LogY ^ 2) 0 q11EdgeS004G010082P08LogP0 q11EdgeS004G010082P08LogP1 q11EdgeS004G010082P08LogP0_exact hBridge19
theorem q11EdgeS004G010082P08LogP2_exact : (q11EdgeS004G010082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G010082P08LogP2 := by
  have hBridge1 : q11EdgeS004G010082P08LogP2 = N3.frac (613243519706248054852002684409437775399099521) (2495575133479498470975340986183428223647606250625) := rfl
  have hBridge2 : q11EdgeS004G010082P08LogP1 = N3.frac (24763754152112075408961) (1579738944724570139625025) := rfl
  have hBridge3 : q11EdgeS004G010082P08LogY = N3.frac (157365034719) (1256876662495) := rfl
  have hInt4 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (157365034719 : Int) * (157365034719 : Int) * (1579738944724570139625025 : Int) = (24763754152112075408961 : Int) * 1256876662495 * 1256876662495 := rfl
  have hBridge8 : (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) = N3.frac (24763754152112075408961) (1579738944724570139625025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P08LogY ^ 2) = (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) := pow_two q11EdgeS004G010082P08LogY
  have hBridge10 : (q11EdgeS004G010082P08LogY ^ 2) = N3.frac (24763754152112075408961) (1579738944724570139625025) := hBridge9.trans hBridge8
  have hInt11 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2495575133479498470975340986183428223647606250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24763754152112075408961 : Int) * (24763754152112075408961 : Int) * (2495575133479498470975340986183428223647606250625 : Int) = (613243519706248054852002684409437775399099521 : Int) * 1579738944724570139625025 * 1579738944724570139625025 := rfl
  have hBridge15 : (q11EdgeS004G010082P08LogP1 * (q11EdgeS004G010082P08LogY ^ 2)) = N3.frac (613243519706248054852002684409437775399099521) (2495575133479498470975340986183428223647606250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2495575133479498470975340986183428223647606250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2495575133479498470975340986183428223647606250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (613243519706248054852002684409437775399099521 : Int) * 2495575133479498470975340986183428223647606250625 = (613243519706248054852002684409437775399099521 : Int) * 2495575133479498470975340986183428223647606250625 := rfl
  have hBridge19 : (q11EdgeS004G010082P08LogP1 * (q11EdgeS004G010082P08LogY ^ 2)) = q11EdgeS004G010082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P08LogY ^ 2) 1 q11EdgeS004G010082P08LogP1 q11EdgeS004G010082P08LogP2 q11EdgeS004G010082P08LogP1_exact hBridge19
theorem q11EdgeS004G010082P08LogP3_exact : (q11EdgeS004G010082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G010082P08LogP3 := by
  have hBridge1 : q11EdgeS004G010082P08LogP3 = N3.frac (15186211757381423606946966034893809339710151777670897335807214207681) (3942357227843781183098180428121241308077551493884303213517970183671890625) := rfl
  have hBridge2 : q11EdgeS004G010082P08LogP2 = N3.frac (613243519706248054852002684409437775399099521) (2495575133479498470975340986183428223647606250625) := rfl
  have hBridge3 : q11EdgeS004G010082P08LogY = N3.frac (157365034719) (1256876662495) := rfl
  have hInt4 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (157365034719 : Int) * (157365034719 : Int) * (1579738944724570139625025 : Int) = (24763754152112075408961 : Int) * 1256876662495 * 1256876662495 := rfl
  have hBridge8 : (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) = N3.frac (24763754152112075408961) (1579738944724570139625025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P08LogY ^ 2) = (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) := pow_two q11EdgeS004G010082P08LogY
  have hBridge10 : (q11EdgeS004G010082P08LogY ^ 2) = N3.frac (24763754152112075408961) (1579738944724570139625025) := hBridge9.trans hBridge8
  have hInt11 : (2495575133479498470975340986183428223647606250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3942357227843781183098180428121241308077551493884303213517970183671890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (613243519706248054852002684409437775399099521 : Int) * (24763754152112075408961 : Int) * (3942357227843781183098180428121241308077551493884303213517970183671890625 : Int) = (15186211757381423606946966034893809339710151777670897335807214207681 : Int) * 2495575133479498470975340986183428223647606250625 * 1579738944724570139625025 := rfl
  have hBridge15 : (q11EdgeS004G010082P08LogP2 * (q11EdgeS004G010082P08LogY ^ 2)) = N3.frac (15186211757381423606946966034893809339710151777670897335807214207681) (3942357227843781183098180428121241308077551493884303213517970183671890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3942357227843781183098180428121241308077551493884303213517970183671890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3942357227843781183098180428121241308077551493884303213517970183671890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15186211757381423606946966034893809339710151777670897335807214207681 : Int) * 3942357227843781183098180428121241308077551493884303213517970183671890625 = (15186211757381423606946966034893809339710151777670897335807214207681 : Int) * 3942357227843781183098180428121241308077551493884303213517970183671890625 := rfl
  have hBridge19 : (q11EdgeS004G010082P08LogP2 * (q11EdgeS004G010082P08LogY ^ 2)) = q11EdgeS004G010082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P08LogY ^ 2) 2 q11EdgeS004G010082P08LogP2 q11EdgeS004G010082P08LogP3 q11EdgeS004G010082P08LogP2_exact hBridge19
theorem q11EdgeS004G010082P08LogP4_exact : (q11EdgeS004G010082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G010082P08LogP4 := by
  have hBridge1 : q11EdgeS004G010082P08LogP4 = N3.frac (376067614461707446387480615751617508854342549838803041426847486073992192922891977662429441) (6227895246841216610185085226297810025408437412587183773983263594779217489431066634598570312890625) := rfl
  have hBridge2 : q11EdgeS004G010082P08LogP3 = N3.frac (15186211757381423606946966034893809339710151777670897335807214207681) (3942357227843781183098180428121241308077551493884303213517970183671890625) := rfl
  have hBridge3 : q11EdgeS004G010082P08LogY = N3.frac (157365034719) (1256876662495) := rfl
  have hInt4 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (157365034719 : Int) * (157365034719 : Int) * (1579738944724570139625025 : Int) = (24763754152112075408961 : Int) * 1256876662495 * 1256876662495 := rfl
  have hBridge8 : (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) = N3.frac (24763754152112075408961) (1579738944724570139625025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P08LogY ^ 2) = (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) := pow_two q11EdgeS004G010082P08LogY
  have hBridge10 : (q11EdgeS004G010082P08LogY ^ 2) = N3.frac (24763754152112075408961) (1579738944724570139625025) := hBridge9.trans hBridge8
  have hInt11 : (3942357227843781183098180428121241308077551493884303213517970183671890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6227895246841216610185085226297810025408437412587183773983263594779217489431066634598570312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15186211757381423606946966034893809339710151777670897335807214207681 : Int) * (24763754152112075408961 : Int) * (6227895246841216610185085226297810025408437412587183773983263594779217489431066634598570312890625 : Int) = (376067614461707446387480615751617508854342549838803041426847486073992192922891977662429441 : Int) * 3942357227843781183098180428121241308077551493884303213517970183671890625 * 1579738944724570139625025 := rfl
  have hBridge15 : (q11EdgeS004G010082P08LogP3 * (q11EdgeS004G010082P08LogY ^ 2)) = N3.frac (376067614461707446387480615751617508854342549838803041426847486073992192922891977662429441) (6227895246841216610185085226297810025408437412587183773983263594779217489431066634598570312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6227895246841216610185085226297810025408437412587183773983263594779217489431066634598570312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6227895246841216610185085226297810025408437412587183773983263594779217489431066634598570312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (376067614461707446387480615751617508854342549838803041426847486073992192922891977662429441 : Int) * 6227895246841216610185085226297810025408437412587183773983263594779217489431066634598570312890625 = (376067614461707446387480615751617508854342549838803041426847486073992192922891977662429441 : Int) * 6227895246841216610185085226297810025408437412587183773983263594779217489431066634598570312890625 := rfl
  have hBridge19 : (q11EdgeS004G010082P08LogP3 * (q11EdgeS004G010082P08LogY ^ 2)) = q11EdgeS004G010082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P08LogY ^ 2) 3 q11EdgeS004G010082P08LogP3 q11EdgeS004G010082P08LogP4 q11EdgeS004G010082P08LogP3_exact hBridge19
theorem q11EdgeS004G010082P08LogP5_exact : (q11EdgeS004G010082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G010082P08LogP5 := by
  have hBridge1 : q11EdgeS004G010082P08LogP5 = N3.frac (9312845949100990952175074039066850557688444712503024227698289813030230903676568655013232652306131888404881620801) (9838448665100109792022816036769550868977721645923143741988260195426067374776870985089558723676586249102405057861337890625) := rfl
  have hBridge2 : q11EdgeS004G010082P08LogP4 = N3.frac (376067614461707446387480615751617508854342549838803041426847486073992192922891977662429441) (6227895246841216610185085226297810025408437412587183773983263594779217489431066634598570312890625) := rfl
  have hBridge3 : q11EdgeS004G010082P08LogY = N3.frac (157365034719) (1256876662495) := rfl
  have hInt4 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (157365034719 : Int) * (157365034719 : Int) * (1579738944724570139625025 : Int) = (24763754152112075408961 : Int) * 1256876662495 * 1256876662495 := rfl
  have hBridge8 : (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) = N3.frac (24763754152112075408961) (1579738944724570139625025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P08LogY ^ 2) = (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) := pow_two q11EdgeS004G010082P08LogY
  have hBridge10 : (q11EdgeS004G010082P08LogY ^ 2) = N3.frac (24763754152112075408961) (1579738944724570139625025) := hBridge9.trans hBridge8
  have hInt11 : (6227895246841216610185085226297810025408437412587183773983263594779217489431066634598570312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9838448665100109792022816036769550868977721645923143741988260195426067374776870985089558723676586249102405057861337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (376067614461707446387480615751617508854342549838803041426847486073992192922891977662429441 : Int) * (24763754152112075408961 : Int) * (9838448665100109792022816036769550868977721645923143741988260195426067374776870985089558723676586249102405057861337890625 : Int) = (9312845949100990952175074039066850557688444712503024227698289813030230903676568655013232652306131888404881620801 : Int) * 6227895246841216610185085226297810025408437412587183773983263594779217489431066634598570312890625 * 1579738944724570139625025 := rfl
  have hBridge15 : (q11EdgeS004G010082P08LogP4 * (q11EdgeS004G010082P08LogY ^ 2)) = N3.frac (9312845949100990952175074039066850557688444712503024227698289813030230903676568655013232652306131888404881620801) (9838448665100109792022816036769550868977721645923143741988260195426067374776870985089558723676586249102405057861337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9838448665100109792022816036769550868977721645923143741988260195426067374776870985089558723676586249102405057861337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9838448665100109792022816036769550868977721645923143741988260195426067374776870985089558723676586249102405057861337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9312845949100990952175074039066850557688444712503024227698289813030230903676568655013232652306131888404881620801 : Int) * 9838448665100109792022816036769550868977721645923143741988260195426067374776870985089558723676586249102405057861337890625 = (9312845949100990952175074039066850557688444712503024227698289813030230903676568655013232652306131888404881620801 : Int) * 9838448665100109792022816036769550868977721645923143741988260195426067374776870985089558723676586249102405057861337890625 := rfl
  have hBridge19 : (q11EdgeS004G010082P08LogP4 * (q11EdgeS004G010082P08LogY ^ 2)) = q11EdgeS004G010082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P08LogY ^ 2) 4 q11EdgeS004G010082P08LogP4 q11EdgeS004G010082P08LogP5 q11EdgeS004G010082P08LogP4_exact hBridge19
theorem q11EdgeS004G010082P08LogP6_exact : (q11EdgeS004G010082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G010082P08LogP6 := by
  have hBridge1 : q11EdgeS004G010082P08LogP6 = N3.frac (230621027540029786377576208917104512918919609638740415895197932270995261256955002450882807738971747698919836345340233637352064599397761) (15542180511932103220099410407658024490805751529941216092901384137712136048207111536221239508138160438000562444789705396117248359425905761962890625) := rfl
  have hBridge2 : q11EdgeS004G010082P08LogP5 = N3.frac (9312845949100990952175074039066850557688444712503024227698289813030230903676568655013232652306131888404881620801) (9838448665100109792022816036769550868977721645923143741988260195426067374776870985089558723676586249102405057861337890625) := rfl
  have hBridge3 : q11EdgeS004G010082P08LogY = N3.frac (157365034719) (1256876662495) := rfl
  have hInt4 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (157365034719 : Int) * (157365034719 : Int) * (1579738944724570139625025 : Int) = (24763754152112075408961 : Int) * 1256876662495 * 1256876662495 := rfl
  have hBridge8 : (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) = N3.frac (24763754152112075408961) (1579738944724570139625025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P08LogY ^ 2) = (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) := pow_two q11EdgeS004G010082P08LogY
  have hBridge10 : (q11EdgeS004G010082P08LogY ^ 2) = N3.frac (24763754152112075408961) (1579738944724570139625025) := hBridge9.trans hBridge8
  have hInt11 : (9838448665100109792022816036769550868977721645923143741988260195426067374776870985089558723676586249102405057861337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15542180511932103220099410407658024490805751529941216092901384137712136048207111536221239508138160438000562444789705396117248359425905761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9312845949100990952175074039066850557688444712503024227698289813030230903676568655013232652306131888404881620801 : Int) * (24763754152112075408961 : Int) * (15542180511932103220099410407658024490805751529941216092901384137712136048207111536221239508138160438000562444789705396117248359425905761962890625 : Int) = (230621027540029786377576208917104512918919609638740415895197932270995261256955002450882807738971747698919836345340233637352064599397761 : Int) * 9838448665100109792022816036769550868977721645923143741988260195426067374776870985089558723676586249102405057861337890625 * 1579738944724570139625025 := rfl
  have hBridge15 : (q11EdgeS004G010082P08LogP5 * (q11EdgeS004G010082P08LogY ^ 2)) = N3.frac (230621027540029786377576208917104512918919609638740415895197932270995261256955002450882807738971747698919836345340233637352064599397761) (15542180511932103220099410407658024490805751529941216092901384137712136048207111536221239508138160438000562444789705396117248359425905761962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15542180511932103220099410407658024490805751529941216092901384137712136048207111536221239508138160438000562444789705396117248359425905761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15542180511932103220099410407658024490805751529941216092901384137712136048207111536221239508138160438000562444789705396117248359425905761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (230621027540029786377576208917104512918919609638740415895197932270995261256955002450882807738971747698919836345340233637352064599397761 : Int) * 15542180511932103220099410407658024490805751529941216092901384137712136048207111536221239508138160438000562444789705396117248359425905761962890625 = (230621027540029786377576208917104512918919609638740415895197932270995261256955002450882807738971747698919836345340233637352064599397761 : Int) * 15542180511932103220099410407658024490805751529941216092901384137712136048207111536221239508138160438000562444789705396117248359425905761962890625 := rfl
  have hBridge19 : (q11EdgeS004G010082P08LogP5 * (q11EdgeS004G010082P08LogY ^ 2)) = q11EdgeS004G010082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P08LogY ^ 2) 5 q11EdgeS004G010082P08LogP5 q11EdgeS004G010082P08LogP6 q11EdgeS004G010082P08LogP5_exact hBridge19
def q11EdgeS004G010082P08LogPositive : QI := ⟨((34597147385 : Rat) / 137438953472), ((138388589545 : Rat) / 549755813888)⟩
theorem q11EdgeS004G010082P08LogPositive_exact : logPos q11EdgeS004G010082P08LogArgument q11EdgeS004G010082P08LogK = q11EdgeS004G010082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G010082P08LogArgument q11EdgeS004G010082P08LogK q11EdgeS004G010082P08LogDown q11EdgeS004G010082P08LogUp q11EdgeS004G010082P08LogY q11EdgeS004G010082P08LogH0 q11EdgeS004G010082P08LogP6 q11EdgeS004G010082P08LogPositive
    q11EdgeS004G010082P08LogDown_exact q11EdgeS004G010082P08LogUp_exact q11EdgeS004G010082P08LogY_exact q11EdgeS004G010082P08LogH0_exact q11EdgeS004G010082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P08LogDown = N3.frac (707120848607) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G010082P08LogUp = N3.frac (1414241697215) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G010082P08LogY = N3.frac (157365034719) (1256876662495) := rfl
  have hBridge7 : q11EdgeS004G010082P08LogH0 = N3.frac (761556669714956723035065336118517468382443206922892804735380292918271775427082875993410380581180787711824633045022149099932) (757560547212708453985756834831255416911284566736082068133096035047807187857819065851896021723097141180885189455323017578125) := rfl
  have hBridge8 : q11EdgeS004G010082P08LogP6 = N3.frac (230621027540029786377576208917104512918919609638740415895197932270995261256955002450882807738971747698919836345340233637352064599397761) (15542180511932103220099410407658024490805751529941216092901384137712136048207111536221239508138160438000562444789705396117248359425905761962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (707120848607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 707120848606 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G010082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1256876662495 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1256876662494 rfl
  have hInt15 : (0 : Int) * 1256876662495 ≤ (157365034719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157365034719 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G010082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (757560547212708453985756834831255416911284566736082068133096035047807187857819065851896021723097141180885189455323017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (952160172218594876495089330829343274918345127742448925287542939982205446043007116077509695751094353862106800012382161245745967919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (157365034719 : Int) * (761556669714956723035065336118517468382443206922892804735380292918271775427082875993410380581180787711824633045022149099932 : Int) * (952160172218594876495089330829343274918345127742448925287542939982205446043007116077509695751094353862106800012382161245745967919921875 : Int) = (119842391770180180553995523672723906110811160027466727373098407402752227769560667833593396155372518056287051945969345183234793780539108 : Int) * 1256876662495 * 757560547212708453985756834831255416911284566736082068133096035047807187857819065851896021723097141180885189455323017578125 := rfl
  have hBridge21 : (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogH0) = N3.frac (119842391770180180553995523672723906110811160027466727373098407402752227769560667833593396155372518056287051945969345183234793780539108) (952160172218594876495089330829343274918345127742448925287542939982205446043007116077509695751094353862106800012382161245745967919921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (952160172218594876495089330829343274918345127742448925287542939982205446043007116077509695751094353862106800012382161245745967919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (952160172218594876495089330829343274918345127742448925287542939982205446043007116077509695751094353862106800012382161245745967919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (119842391770180180553995523672723906110811160027466727373098407402752227769560667833593396155372518056287051945969345183234793780539108 : Int) * (952160172218594876495089330829343274918345127742448925287542939982205446043007116077509695751094353862106800012382161245745967919921875 : Int) = (239684783540360361107991047345447812221622320054933454746196814805504455539121335667186792310745036112574103891938690366469587561078216 : Int) * 1 * 952160172218594876495089330829343274918345127742448925287542939982205446043007116077509695751094353862106800012382161245745967919921875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogH0)) = N3.frac (239684783540360361107991047345447812221622320054933454746196814805504455539121335667186792310745036112574103891938690366469587561078216) (952160172218594876495089330829343274918345127742448925287542939982205446043007116077509695751094353862106800012382161245745967919921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15542180511932103220099410407658024490805751529941216092901384137712136048207111536221239508138160438000562444789705396117248359425905761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (19534603969732052419324389355294485211308904796302755746387475556173563021327932776169963816920726482662994296540122620406139049698246608338307888792724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (157365034719 : Int) * (230621027540029786377576208917104512918919609638740415895197932270995261256955002450882807738971747698919836345340233637352064599397761 : Int) * (19534603969732052419324389355294485211308904796302755746387475556173563021327932776169963816920726482662994296540122620406139049698246608338307888792724609375 : Int) = (36291686005768242495601433359308549068437368402770312594776322077202179804385199540903903132043490966000628405282263940209479300910559486255864159 : Int) * 1256876662495 * 15542180511932103220099410407658024490805751529941216092901384137712136048207111536221239508138160438000562444789705396117248359425905761962890625 := rfl
  have hBridge31 : (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogP6) = N3.frac (36291686005768242495601433359308549068437368402770312594776322077202179804385199540903903132043490966000628405282263940209479300910559486255864159) (19534603969732052419324389355294485211308904796302755746387475556173563021327932776169963816920726482662994296540122620406139049698246608338307888792724609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1256876662495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (157365034719 : Int) * (157365034719 : Int) * (1579738944724570139625025 : Int) = (24763754152112075408961 : Int) * 1256876662495 * 1256876662495 := rfl
  have hBridge36 : (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) = N3.frac (24763754152112075408961) (1579738944724570139625025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G010082P08LogY ^ 2) = (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogY) := pow_two q11EdgeS004G010082P08LogY
  have hBridge38 : (q11EdgeS004G010082P08LogY ^ 2) = N3.frac (24763754152112075408961) (1579738944724570139625025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1579738944724570139625025 - (24763754152112075408961 : Int) * 1) * (1579738944724570139625025 : Int) = (1554975190572458064216064 : Int) * 1 * 1579738944724570139625025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G010082P08LogY ^ 2)) = N3.frac (1554975190572458064216064) (1579738944724570139625025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (19534603969732052419324389355294485211308904796302755746387475556173563021327932776169963816920726482662994296540122620406139049698246608338307888792724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1579738944724570139625025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19228382405858624137959337786003471996364055795121761349708119633785980122235960264549730464664816876671796230461597216946755647412536710154892083200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1554975190572458064216064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (36291686005768242495601433359308549068437368402770312594776322077202179804385199540903903132043490966000628405282263940209479300910559486255864159 : Int) * 1579738944724570139625025 * (19228382405858624137959337786003471996364055795121761349708119633785980122235960264549730464664816876671796230461597216946755647412536710154892083200000000000 : Int) = (36291686005768242495601433359308549068437368402770312594776322077202179804385199540903903132043490966000628405282263940209479300910559486255864159 : Int) * 19534603969732052419324389355294485211308904796302755746387475556173563021327932776169963816920726482662994296540122620406139049698246608338307888792724609375 * (1554975190572458064216064 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogP6) / ((1 : Rat) - (q11EdgeS004G010082P08LogY ^ 2))) = N3.frac (36291686005768242495601433359308549068437368402770312594776322077202179804385199540903903132043490966000628405282263940209479300910559486255864159) (19228382405858624137959337786003471996364055795121761349708119633785980122235960264549730464664816876671796230461597216946755647412536710154892083200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (19228382405858624137959337786003471996364055795121761349708119633785980122235960264549730464664816876671796230461597216946755647412536710154892083200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9614191202929312068979668893001735998182027897560880674854059816892990061117980132274865232332408438335898115230798608473377823706268355077446041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (36291686005768242495601433359308549068437368402770312594776322077202179804385199540903903132043490966000628405282263940209479300910559486255864159 : Int) * (9614191202929312068979668893001735998182027897560880674854059816892990061117980132274865232332408438335898115230798608473377823706268355077446041600000000000 : Int) = (36291686005768242495601433359308549068437368402770312594776322077202179804385199540903903132043490966000628405282263940209479300910559486255864159 : Int) * 1 * 19228382405858624137959337786003471996364055795121761349708119633785980122235960264549730464664816876671796230461597216946755647412536710154892083200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogP6) / ((1 : Rat) - (q11EdgeS004G010082P08LogY ^ 2)))) = N3.frac (36291686005768242495601433359308549068437368402770312594776322077202179804385199540903903132043490966000628405282263940209479300910559486255864159) (9614191202929312068979668893001735998182027897560880674854059816892990061117980132274865232332408438335898115230798608473377823706268355077446041600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G010082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G010082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G010082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G010082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1414241697215 : Int) * 549755813888 - (707120848607 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G010082P08LogUp - q11EdgeS004G010082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1414241697214 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (707120848607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1414241697214 : Int) = (1 : Int) * 1099511627776 * (707120848607 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G010082P08LogUp - q11EdgeS004G010082P08LogDown) / q11EdgeS004G010082P08LogDown) = N3.frac (1) (1414241697214) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (952160172218594876495089330829343274918345127742448925287542939982205446043007116077509695751094353862106800012382161245745967919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (9614191202929312068979668893001735998182027897560880674854059816892990061117980132274865232332408438335898115230798608473377823706268355077446041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (740292722625557029311434504761133671860016148112187811963762605900760234706084470185164622889595449751864154872771492852450092425382663340963345203200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((239684783540360361107991047345447812221622320054933454746196814805504455539121335667186792310745036112574103891938690366469587561078216 : Int) * 9614191202929312068979668893001735998182027897560880674854059816892990061117980132274865232332408438335898115230798608473377823706268355077446041600000000000 - (36291686005768242495601433359308549068437368402770312594776322077202179804385199540903903132043490966000628405282263940209479300910559486255864159 : Int) * 952160172218594876495089330829343274918345127742448925287542939982205446043007116077509695751094353862106800012382161245745967919921875) * (740292722625557029311434504761133671860016148112187811963762605900760234706084470185164622889595449751864154872771492852450092425382663340963345203200000000000 : Int) = (186351945978700646372519845636524978831106172065096946437492674926588566065355250713849114584164356105273158922063040399840023488704723761277508044923612290669 : Int) * 952160172218594876495089330829343274918345127742448925287542939982205446043007116077509695751094353862106800012382161245745967919921875 * 9614191202929312068979668893001735998182027897560880674854059816892990061117980132274865232332408438335898115230798608473377823706268355077446041600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogP6) / ((1 : Rat) - (q11EdgeS004G010082P08LogY ^ 2))))) = N3.frac (186351945978700646372519845636524978831106172065096946437492674926588566065355250713849114584164356105273158922063040399840023488704723761277508044923612290669) (740292722625557029311434504761133671860016148112187811963762605900760234706084470185164622889595449751864154872771492852450092425382663340963345203200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G010082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (740292722625557029311434504761133671860016148112187811963762605900760234706084470185164622889595449751864154872771492852450092425382663340963345203200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (740292722625557029311434504761133671860016148112187811963762605900760234706084470185164622889595449751864154872771492852450092425382663340963345203200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((186351945978700646372519845636524978831106172065096946437492674926588566065355250713849114584164356105273158922063040399840023488704723761277508044923612290669 : Int) * 1 + (0 : Int) * 740292722625557029311434504761133671860016148112187811963762605900760234706084470185164622889595449751864154872771492852450092425382663340963345203200000000000) * (740292722625557029311434504761133671860016148112187811963762605900760234706084470185164622889595449751864154872771492852450092425382663340963345203200000000000 : Int) = (186351945978700646372519845636524978831106172065096946437492674926588566065355250713849114584164356105273158922063040399840023488704723761277508044923612290669 : Int) * 740292722625557029311434504761133671860016148112187811963762605900760234706084470185164622889595449751864154872771492852450092425382663340963345203200000000000 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogP6) / ((1 : Rat) - (q11EdgeS004G010082P08LogY ^ 2))))) + ((q11EdgeS004G010082P08LogK : Rat) * L2.lo)) = N3.frac (186351945978700646372519845636524978831106172065096946437492674926588566065355250713849114584164356105273158922063040399840023488704723761277508044923612290669) (740292722625557029311434504761133671860016148112187811963762605900760234706084470185164622889595449751864154872771492852450092425382663340963345203200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (952160172218594876495089330829343274918345127742448925287542939982205446043007116077509695751094353862106800012382161245745967919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (9614191202929312068979668893001735998182027897560880674854059816892990061117980132274865232332408438335898115230798608473377823706268355077446041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (148058544525111405862286900952226734372003229622437562392752521180152046941216894037032924577919089950372830974554298570490018485076532668192669040640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((239684783540360361107991047345447812221622320054933454746196814805504455539121335667186792310745036112574103891938690366469587561078216 : Int) * 9614191202929312068979668893001735998182027897560880674854059816892990061117980132274865232332408438335898115230798608473377823706268355077446041600000000000 + (36291686005768242495601433359308549068437368402770312594776322077202179804385199540903903132043490966000628405282263940209479300910559486255864159 : Int) * 952160172218594876495089330829343274918345127742448925287542939982205446043007116077509695751094353862106800012382161245745967919921875) * (148058544525111405862286900952226734372003229622437562392752521180152046941216894037032924577919089950372830974554298570490018485076532668192669040640000000000 : Int) = (37270389196857913203481630996169519913687937724327260234303860613236823933048877280744887062692711437521571306165427434850698427099396714723546841161403074231 : Int) * 952160172218594876495089330829343274918345127742448925287542939982205446043007116077509695751094353862106800012382161245745967919921875 * 9614191202929312068979668893001735998182027897560880674854059816892990061117980132274865232332408438335898115230798608473377823706268355077446041600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogP6) / ((1 : Rat) - (q11EdgeS004G010082P08LogY ^ 2))))) = N3.frac (37270389196857913203481630996169519913687937724327260234303860613236823933048877280744887062692711437521571306165427434850698427099396714723546841161403074231) (148058544525111405862286900952226734372003229622437562392752521180152046941216894037032924577919089950372830974554298570490018485076532668192669040640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (148058544525111405862286900952226734372003229622437562392752521180152046941216894037032924577919089950372830974554298570490018485076532668192669040640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1414241697214 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (148058544525111405862286900952226734372003229622437562392752521180152046941216894037032924577919089950372830974554298570490018485076532668192669040640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((37270389196857913203481630996169519913687937724327260234303860613236823933048877280744887062692711437521571306165427434850698427099396714723546841161403074231 : Int) * 1414241697214 + (1 : Int) * 148058544525111405862286900952226734372003229622437562392752521180152046941216894037032924577919089950372830974554298570490018485076532668192669040640000000000) * (148058544525111405862286900952226734372003229622437562392752521180152046941216894037032924577919089950372830974554298570490018485076532668192669040640000000000 : Int) = (37270389196962604321567585370764580848869007904754315066792686480630368747728410418990206951922744844097542132560256234843335707806066220037849038921403074231 : Int) * 148058544525111405862286900952226734372003229622437562392752521180152046941216894037032924577919089950372830974554298570490018485076532668192669040640000000000 * 1414241697214 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogP6) / ((1 : Rat) - (q11EdgeS004G010082P08LogY ^ 2))))) + ((q11EdgeS004G010082P08LogUp - q11EdgeS004G010082P08LogDown) / q11EdgeS004G010082P08LogDown)) = N3.frac (37270389196962604321567585370764580848869007904754315066792686480630368747728410418990206951922744844097542132560256234843335707806066220037849038921403074231) (148058544525111405862286900952226734372003229622437562392752521180152046941216894037032924577919089950372830974554298570490018485076532668192669040640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G010082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (148058544525111405862286900952226734372003229622437562392752521180152046941216894037032924577919089950372830974554298570490018485076532668192669040640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (148058544525111405862286900952226734372003229622437562392752521180152046941216894037032924577919089950372830974554298570490018485076532668192669040640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((37270389196962604321567585370764580848869007904754315066792686480630368747728410418990206951922744844097542132560256234843335707806066220037849038921403074231 : Int) * 1 + (0 : Int) * 148058544525111405862286900952226734372003229622437562392752521180152046941216894037032924577919089950372830974554298570490018485076532668192669040640000000000) * (148058544525111405862286900952226734372003229622437562392752521180152046941216894037032924577919089950372830974554298570490018485076532668192669040640000000000 : Int) = (37270389196962604321567585370764580848869007904754315066792686480630368747728410418990206951922744844097542132560256234843335707806066220037849038921403074231 : Int) * 148058544525111405862286900952226734372003229622437562392752521180152046941216894037032924577919089950372830974554298570490018485076532668192669040640000000000 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogP6) / ((1 : Rat) - (q11EdgeS004G010082P08LogY ^ 2))))) + ((q11EdgeS004G010082P08LogUp - q11EdgeS004G010082P08LogDown) / q11EdgeS004G010082P08LogDown)) + ((q11EdgeS004G010082P08LogK : Rat) * L2.hi)) = N3.frac (37270389196962604321567585370764580848869007904754315066792686480630368747728410418990206951922744844097542132560256234843335707806066220037849038921403074231) (148058544525111405862286900952226734372003229622437562392752521180152046941216894037032924577919089950372830974554298570490018485076532668192669040640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (740292722625557029311434504761133671860016148112187811963762605900760234706084470185164622889595449751864154872771492852450092425382663340963345203200000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (276777179080 : Int) * 740292722625557029311434504761133671860016148112187811963762605900760234706084470185164622889595449751864154872771492852450092425382663340963345203200000000000 ≤ (186351945978700646372519845636524978831106172065096946437492674926588566065355250713849114584164356105273158922063040399840023488704723761277508044923612290669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 511799431988928134716423394455842912236273050246966000607635387759694742046596374096665669302967826465140976974234868077116223533495212708950894235392246022144 rfl
  have hInt114 : (186351945978700646372519845636524978831106172065096946437492674926588566065355250713849114584164356105273158922063040399840023488704723761277508044923612290669 : Int) * 1099511627776 < ((276777179080 : Int)+1) * 740292722625557029311434504761133671860016148112187811963762605900760234706084470185164622889595449751864154872771492852450092425382663340963345203200000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228493290636628894595011110305290759623743097865221811356127218141065492659488096088498953586627623286723177898536624775333868891887450632012450967807753977855 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogP6) / ((1 : Rat) - (q11EdgeS004G010082P08LogY ^ 2))))) + ((q11EdgeS004G010082P08LogK : Rat) * L2.lo))) = N3.frac (276777179080) 1099511627776 := root129_rdn_cert (276777179080 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (148058544525111405862286900952226734372003229622437562392752521180152046941216894037032924577919089950372830974554298570490018485076532668192669040640000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((276777179090 : Int)-1) * 148058544525111405862286900952226734372003229622437562392752521180152046941216894037032924577919089950372830974554298570490018485076532668192669040640000000000 < (37270389196962604321567585370764580848869007904754315066792686480630368747728410418990206951922744844097542132560256234843335707806066220037849038921403074231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113958514584241879053945278212748897058837069349712965514716707894860305664722663819546862385358734927928205776956435704525023145541412096105974296577369440255 rfl
  have hInt118 : (37270389196962604321567585370764580848869007904754315066792686480630368747728410418990206951922744844097542132560256234843335707806066220037849038921403074231 : Int) * 1099511627776 ≤ (276777179090 : Int) * 148058544525111405862286900952226734372003229622437562392752521180152046941216894037032924577919089950372830974554298570490018485076532668192669040640000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34100029940869526808341622739477837313166160272724596878035813285291741276494230217486062192560355022444625197597862865964995339535120572086694744062630559744 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogP6) / ((1 : Rat) - (q11EdgeS004G010082P08LogY ^ 2))))) + ((q11EdgeS004G010082P08LogUp - q11EdgeS004G010082P08LogDown) / q11EdgeS004G010082P08LogDown)) + ((q11EdgeS004G010082P08LogK : Rat) * L2.hi))) = N3.frac (276777179090) 1099511627776 := root129_rup_cert (276777179090 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G010082P08LogPositive.lo = N3.frac (34597147385) (137438953472) := rfl
  have hBridge121 : q11EdgeS004G010082P08LogPositive.hi = N3.frac (138388589545) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (276777179080 : Int) * 137438953472 = (34597147385 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogP6) / ((1 : Rat) - (q11EdgeS004G010082P08LogY ^ 2))))) + ((q11EdgeS004G010082P08LogK : Rat) * L2.lo))) = q11EdgeS004G010082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (276777179090 : Int) * 549755813888 = (138388589545 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P08LogY * q11EdgeS004G010082P08LogP6) / ((1 : Rat) - (q11EdgeS004G010082P08LogY ^ 2))))) + ((q11EdgeS004G010082P08LogUp - q11EdgeS004G010082P08LogDown) / q11EdgeS004G010082P08LogDown)) + ((q11EdgeS004G010082P08LogK : Rat) * L2.hi))) = q11EdgeS004G010082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G010082P08LogValue : QI := ⟨((34597147385 : Rat) / 137438953472), ((138388589545 : Rat) / 549755813888)⟩
theorem q11EdgeS004G010082P08LogValue_exact : logI q11EdgeS004G010082P08LogArgument = q11EdgeS004G010082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G010082P08LogArgument q11EdgeS004G010082P08LogK q11EdgeS004G010082P08LogPositive q11EdgeS004G010082P08LogValue q11EdgeS004G010082P08LogK_exact q11EdgeS004G010082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P08LogArgument = N3.frac (9542713875684460862324631608431865221441) (7419046466755587434695464801186025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7419046466755587434695464801186025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7419046466755587434695464801186024999999 rfl
  have hInt7 : (0 : Int) * 7419046466755587434695464801186025000000 < (9542713875684460862324631608431865221441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9542713875684460862324631608431865221440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G010082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082P08LogPositive.lo = N3.frac (34597147385) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G010082P08LogPositive.hi = N3.frac (138388589545) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G010082P08LogValue.lo = N3.frac (34597147385) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G010082P08LogValue.hi = N3.frac (138388589545) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34597147385 : Int) * 137438953472 = (34597147385 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G010082P08LogPositive.lo = q11EdgeS004G010082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (138388589545 : Int) * 549755813888 = (138388589545 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G010082P08LogPositive.hi = q11EdgeS004G010082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G010082P08AtanMagnitude : Rat := ((79129706609327024479 : Rat) / 57281789493750000000)
def q11EdgeS004G010082P08AtanReduced : Rat := ((57281789493750000000 : Rat) / 79129706609327024479)
def q11EdgeS004G010082P08AtanRatio : Rat := ((-8261961852981073437 : Rat) / 488364194918558097916)
def q11EdgeS004G010082P08AtanDown : Rat := ((-18601124367 : Rat) / 1099511627776)
def q11EdgeS004G010082P08AtanUp : Rat := ((-9300562183 : Rat) / 549755813888)
def q11EdgeS004G010082P08AtanIndex : Nat := 3
theorem q11EdgeS004G010082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G010082P08AtanArgument = q11EdgeS004G010082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G010082P08AtanArgument = N3.frac (79129706609327024479) (57281789493750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt5 : (0 : Int) * 57281789493750000000 ≤ (79129706609327024479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79129706609327024479 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G010082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G010082P08AtanMagnitude = N3.frac (79129706609327024479) (57281789493750000000) := rfl
  have hInt8 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79129706609327024479 : Int) * 57281789493750000000 = (79129706609327024479 : Int) * 57281789493750000000 := rfl
  have hBridge11 : q11EdgeS004G010082P08AtanArgument = q11EdgeS004G010082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G010082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G010082P08AtanMagnitude = q11EdgeS004G010082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G010082P08AtanMagnitude = N3.frac (79129706609327024479) (57281789493750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt5 : (1 : Int) * 57281789493750000000 < (79129706609327024479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21847917115577024478 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G010082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79129706609327024479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79129706609327024479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57281789493750000000 * (79129706609327024479 : Int) = (57281789493750000000 : Int) * 1 * (79129706609327024479 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G010082P08AtanMagnitude) = N3.frac (57281789493750000000) (79129706609327024479) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G010082P08AtanReduced = N3.frac (57281789493750000000) (79129706609327024479) := rfl
  have hInt14 : (79129706609327024479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79129706609327024479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57281789493750000000 : Int) * 79129706609327024479 = (57281789493750000000 : Int) * 79129706609327024479 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G010082P08AtanMagnitude) = q11EdgeS004G010082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G010082P08AtanIndex_exact : atIdx q11EdgeS004G010082P08AtanReduced = q11EdgeS004G010082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G010082P08AtanReduced = N3.frac (57281789493750000000) (79129706609327024479) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (79129706609327024479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79129706609327024478 rfl
  have hInt12 : (1 : Int) * 79129706609327024479 ≤ (57281789493750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 379124609340672975521 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (79129706609327024479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79129706609327024478 rfl
  have hInt24 : (3 : Int) * 79129706609327024479 ≤ (57281789493750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220865196122018926563 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (79129706609327024479 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79129706609327024478 rfl
  have hInt36 : (5 : Int) * 79129706609327024479 ≤ (57281789493750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62605782903364877605 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G010082P08AtanIndex]
theorem q11EdgeS004G010082P08AtanRatio_exact : (q11EdgeS004G010082P08AtanReduced - (q11EdgeS004G010082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G010082P08AtanReduced * ((q11EdgeS004G010082P08AtanIndex : Rat) / 4)) = q11EdgeS004G010082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G010082P08AtanReduced = N3.frac (57281789493750000000) (79129706609327024479) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G010082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G010082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G010082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G010082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (79129706609327024479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (316518826437308097916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57281789493750000000 : Int) * 4 - (3 : Int) * 79129706609327024479) * (316518826437308097916 : Int) = (-8261961852981073437 : Int) * 79129706609327024479 * 4 := rfl
  have hBridge16 : (q11EdgeS004G010082P08AtanReduced - ((q11EdgeS004G010082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-8261961852981073437) (316518826437308097916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (79129706609327024479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79129706609327024479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57281789493750000000 : Int) * (3 : Int) * (79129706609327024479 : Int) = (42961342120312500000 : Int) * 79129706609327024479 * 4 := rfl
  have hBridge22 : (q11EdgeS004G010082P08AtanReduced * ((q11EdgeS004G010082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (42961342120312500000) (79129706609327024479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79129706609327024479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79129706609327024479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 79129706609327024479 + (42961342120312500000 : Int) * 1) * (79129706609327024479 : Int) = (122091048729639524479 : Int) * 1 * 79129706609327024479 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G010082P08AtanReduced * ((q11EdgeS004G010082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (122091048729639524479) (79129706609327024479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (316518826437308097916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (79129706609327024479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (488364194918558097916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (122091048729639524479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-8261961852981073437 : Int) * 79129706609327024479 * (488364194918558097916 : Int) = (-8261961852981073437 : Int) * 316518826437308097916 * (122091048729639524479 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082P08AtanReduced - ((q11EdgeS004G010082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082P08AtanReduced * ((q11EdgeS004G010082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-8261961852981073437) (488364194918558097916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G010082P08AtanRatio = N3.frac (-8261961852981073437) (488364194918558097916) := rfl
  have hInt35 : (488364194918558097916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (488364194918558097916 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-8261961852981073437 : Int) * 488364194918558097916 = (-8261961852981073437 : Int) * 488364194918558097916 := rfl
  have hBridge38 : ((q11EdgeS004G010082P08AtanReduced - ((q11EdgeS004G010082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082P08AtanReduced * ((q11EdgeS004G010082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G010082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G010082P08AtanDown_exact : rdn q11EdgeS004G010082P08AtanRatio = q11EdgeS004G010082P08AtanDown := by
  have hBridge1 : q11EdgeS004G010082P08AtanRatio = N3.frac (-8261961852981073437) (488364194918558097916) := rfl
  have hInt2 : 0 < (488364194918558097916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-18601124367 : Int) * 488364194918558097916 ≤ (-8261961852981073437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 475491362814814533060 rfl
  have hInt4 : (-8261961852981073437 : Int) * 1099511627776 < ((-18601124367 : Int)+1) * 488364194918558097916 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12872832103743564855 rfl
  have hBridge5 : (rdn q11EdgeS004G010082P08AtanRatio) = N3.frac (-18601124367) 1099511627776 := root129_rdn_cert (-18601124367 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082P08AtanDown = N3.frac (-18601124367) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-18601124367 : Int) * 1099511627776 = (-18601124367 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G010082P08AtanRatio) = q11EdgeS004G010082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G010082P08AtanUp_exact : rup q11EdgeS004G010082P08AtanRatio = q11EdgeS004G010082P08AtanUp := by
  have hBridge1 : q11EdgeS004G010082P08AtanRatio = N3.frac (-8261961852981073437) (488364194918558097916) := rfl
  have hInt2 : 0 < (488364194918558097916 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-18601124366 : Int)-1) * 488364194918558097916 < (-8261961852981073437 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 475491362814814533059 rfl
  have hInt4 : (-8261961852981073437 : Int) * 1099511627776 ≤ (-18601124366 : Int) * 488364194918558097916 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12872832103743564856 rfl
  have hBridge5 : (rup q11EdgeS004G010082P08AtanRatio) = N3.frac (-18601124366) 1099511627776 := root129_rup_cert (-18601124366 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082P08AtanUp = N3.frac (-9300562183) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-18601124366 : Int) * 549755813888 = (-9300562183 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G010082P08AtanRatio) = q11EdgeS004G010082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G010082P08AtanH0 : Rat := ((142010196271710019618819346358234396339924600025017972333142630187715327518835587015482866640828184915445845749901827638811 : Rat) / (55 * 2 ^ 400))
def q11EdgeS004G010082P08AtanH1 : Rat := ((117459117132601436444114736544160860682877231566456945821449389949169005678933847808917487917214863 : Rat) / (165 * 2 ^ 320))
def q11EdgeS004G010082P08AtanH2 : Rat := ((19431345379229759805943653097289098821701059893127948663056524772552684251 : Rat) / (55 * 2 ^ 240))
def q11EdgeS004G010082P08AtanH3 : Rat := ((16072940140680412828861085359648641287985146245191 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G010082P08AtanH4 : Rat := ((13295069999311471511411735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G010082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082P08AtanP1 : Rat := ((346001827716601150689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G010082P08AtanP2 : Rat := ((119717264783228544250909826774798885174721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G010082P08AtanP3 : Rat := ((41422392424229364970366417435006269230015222998026451414532769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G010082P08AtanP4 : Rat := ((14332223487177653422290660473785146029927154795287412401127763885082497002697427841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G010082P08AtanP5 : Rat := ((4958975521806267000528789728346672269548837800482954838043447125788606050010948475013035834761144932449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G010082P08AtanP6 : Rat := ((1715814594146854287397726356417281585439883414556428199030227047773510352803286364360527005886457498704173708383054574807361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G010082P08AtanH6_exact : hsum (-q11EdgeS004G010082P08AtanDown ^ 2) 6 0 = q11EdgeS004G010082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G010082P08AtanDown = N3.frac (-18601124367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18601124367 : Int) * (-18601124367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (346001827716601150689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P08AtanDown ^ 2) = (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) := pow_two q11EdgeS004G010082P08AtanDown
  have hBridge8 : (q11EdgeS004G010082P08AtanDown ^ 2) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P08AtanDown ^ 2)) = N3.frac (-346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G010082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G010082P08AtanH5_exact : hsum (-q11EdgeS004G010082P08AtanDown ^ 2) 5 1 = q11EdgeS004G010082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G010082P08AtanDown = N3.frac (-18601124367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18601124367 : Int) * (-18601124367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (346001827716601150689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P08AtanDown ^ 2) = (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) := pow_two q11EdgeS004G010082P08AtanDown
  have hBridge8 : (q11EdgeS004G010082P08AtanDown ^ 2) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P08AtanDown ^ 2)) = N3.frac (-346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-346001827716601150689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P08AtanDown ^ 2)) * q11EdgeS004G010082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082P08AtanDown ^ 2)) * q11EdgeS004G010082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082P08AtanDown ^ 2)) * q11EdgeS004G010082P08AtanH6)) = q11EdgeS004G010082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P08AtanDown ^ 2) 5 0 q11EdgeS004G010082P08AtanH6 q11EdgeS004G010082P08AtanH5 q11EdgeS004G010082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5fcd02366e4c0acf : q11EdgeS004G010082P08AtanH4 = N3.frac (13295069999311471511411735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P08AtanH4_exact : hsum (-q11EdgeS004G010082P08AtanDown ^ 2) 4 2 = q11EdgeS004G010082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G010082P08AtanDown = N3.frac (-18601124367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18601124367 : Int) * (-18601124367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (346001827716601150689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P08AtanDown ^ 2) = (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) := pow_two q11EdgeS004G010082P08AtanDown
  have hBridge8 : (q11EdgeS004G010082P08AtanDown ^ 2) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P08AtanDown ^ 2)) = N3.frac (-346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P08AtanH4 = N3.frac (13295069999311471511411735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5fcd02366e4c0acf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-346001827716601150689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-346001827716601150689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P08AtanDown ^ 2)) * q11EdgeS004G010082P08AtanH5) = N3.frac (-346001827716601150689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-346001827716601150689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295069999311471511411735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082P08AtanDown ^ 2)) * q11EdgeS004G010082P08AtanH5)) = N3.frac (13295069999311471511411735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295069999311471511411735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295069999311471511411735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082P08AtanDown ^ 2)) * q11EdgeS004G010082P08AtanH5)) = q11EdgeS004G010082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P08AtanDown ^ 2) 4 1 q11EdgeS004G010082P08AtanH5 q11EdgeS004G010082P08AtanH4 q11EdgeS004G010082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3804d43a3f04aab4 : q11EdgeS004G010082P08AtanH3 = N3.frac (16072940140680412828861085359648641287985146245191) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P08AtanH3_exact : hsum (-q11EdgeS004G010082P08AtanDown ^ 2) 3 3 = q11EdgeS004G010082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G010082P08AtanDown = N3.frac (-18601124367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18601124367 : Int) * (-18601124367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (346001827716601150689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P08AtanDown ^ 2) = (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) := pow_two q11EdgeS004G010082P08AtanDown
  have hBridge8 : (q11EdgeS004G010082P08AtanDown ^ 2) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P08AtanDown ^ 2)) = N3.frac (-346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P08AtanH3 = N3.frac (16072940140680412828861085359648641287985146245191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3804d43a3f04aab4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P08AtanH4 = N3.frac (13295069999311471511411735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5fcd02366e4c0acf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-346001827716601150689 : Int) * (13295069999311471511411735 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-511124279931324482778257175781704032873103935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P08AtanDown ^ 2)) * q11EdgeS004G010082P08AtanH4) = N3.frac (-511124279931324482778257175781704032873103935) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-511124279931324482778257175781704032873103935 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16072940140680412828861085359648641287985146245191 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082P08AtanDown ^ 2)) * q11EdgeS004G010082P08AtanH4)) = N3.frac (16072940140680412828861085359648641287985146245191) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16072940140680412828861085359648641287985146245191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16072940140680412828861085359648641287985146245191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082P08AtanDown ^ 2)) * q11EdgeS004G010082P08AtanH4)) = q11EdgeS004G010082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P08AtanDown ^ 2) 3 2 q11EdgeS004G010082P08AtanH4 q11EdgeS004G010082P08AtanH3 q11EdgeS004G010082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_de936ee5da68ce03 : q11EdgeS004G010082P08AtanH2 = N3.frac (19431345379229759805943653097289098821701059893127948663056524772552684251) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P08AtanH2_exact : hsum (-q11EdgeS004G010082P08AtanDown ^ 2) 2 4 = q11EdgeS004G010082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G010082P08AtanDown = N3.frac (-18601124367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18601124367 : Int) * (-18601124367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (346001827716601150689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P08AtanDown ^ 2) = (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) := pow_two q11EdgeS004G010082P08AtanDown
  have hBridge8 : (q11EdgeS004G010082P08AtanDown ^ 2) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P08AtanDown ^ 2)) = N3.frac (-346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P08AtanH2 = N3.frac (19431345379229759805943653097289098821701059893127948663056524772552684251) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de936ee5da68ce03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P08AtanH3 = N3.frac (16072940140680412828861085359648641287985146245191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3804d43a3f04aab4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-346001827716601150689 : Int) * (16072940140680412828861085359648641287985146245191 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-794466666493563894523882176600970480252594500771975256228688333226657 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P08AtanDown ^ 2)) * q11EdgeS004G010082P08AtanH3) = N3.frac (-794466666493563894523882176600970480252594500771975256228688333226657) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-794466666493563894523882176600970480252594500771975256228688333226657 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19431345379229759805943653097289098821701059893127948663056524772552684251 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082P08AtanDown ^ 2)) * q11EdgeS004G010082P08AtanH3)) = N3.frac (19431345379229759805943653097289098821701059893127948663056524772552684251) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19431345379229759805943653097289098821701059893127948663056524772552684251 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19431345379229759805943653097289098821701059893127948663056524772552684251 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082P08AtanDown ^ 2)) * q11EdgeS004G010082P08AtanH3)) = q11EdgeS004G010082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P08AtanDown ^ 2) 2 3 q11EdgeS004G010082P08AtanH3 q11EdgeS004G010082P08AtanH2 q11EdgeS004G010082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_917e01643a869e4e : q11EdgeS004G010082P08AtanH1 = N3.frac (117459117132601436444114736544160860682877231566456945821449389949169005678933847808917487917214863) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P08AtanH1_exact : hsum (-q11EdgeS004G010082P08AtanDown ^ 2) 1 5 = q11EdgeS004G010082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G010082P08AtanDown = N3.frac (-18601124367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18601124367 : Int) * (-18601124367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (346001827716601150689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P08AtanDown ^ 2) = (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) := pow_two q11EdgeS004G010082P08AtanDown
  have hBridge8 : (q11EdgeS004G010082P08AtanDown ^ 2) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P08AtanDown ^ 2)) = N3.frac (-346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P08AtanH1 = N3.frac (117459117132601436444114736544160860682877231566456945821449389949169005678933847808917487917214863) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_917e01643a869e4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P08AtanH2 = N3.frac (19431345379229759805943653097289098821701059893127948663056524772552684251) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de936ee5da68ce03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-346001827716601150689 : Int) * (19431345379229759805943653097289098821701059893127948663056524772552684251 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-6723281016206029203819098388168540090505721052985508545966160351026413000460814115142288098939 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P08AtanDown ^ 2)) * q11EdgeS004G010082P08AtanH2) = N3.frac (-6723281016206029203819098388168540090505721052985508545966160351026413000460814115142288098939) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-6723281016206029203819098388168540090505721052985508545966160351026413000460814115142288098939 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117459117132601436444114736544160860682877231566456945821449389949169005678933847808917487917214863 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082P08AtanDown ^ 2)) * q11EdgeS004G010082P08AtanH2)) = N3.frac (117459117132601436444114736544160860682877231566456945821449389949169005678933847808917487917214863) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117459117132601436444114736544160860682877231566456945821449389949169005678933847808917487917214863 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117459117132601436444114736544160860682877231566456945821449389949169005678933847808917487917214863 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082P08AtanDown ^ 2)) * q11EdgeS004G010082P08AtanH2)) = q11EdgeS004G010082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P08AtanDown ^ 2) 1 4 q11EdgeS004G010082P08AtanH2 q11EdgeS004G010082P08AtanH1 q11EdgeS004G010082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_74a31be9adc8623b : q11EdgeS004G010082P08AtanH0 = N3.frac (142010196271710019618819346358234396339924600025017972333142630187715327518835587015482866640828184915445845749901827638811) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P08AtanH0_exact : hsum (-q11EdgeS004G010082P08AtanDown ^ 2) 0 6 = q11EdgeS004G010082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G010082P08AtanDown = N3.frac (-18601124367) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18601124367 : Int) * (-18601124367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (346001827716601150689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P08AtanDown ^ 2) = (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) := pow_two q11EdgeS004G010082P08AtanDown
  have hBridge8 : (q11EdgeS004G010082P08AtanDown ^ 2) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P08AtanDown ^ 2)) = N3.frac (-346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P08AtanH0 = N3.frac (142010196271710019618819346358234396339924600025017972333142630187715327518835587015482866640828184915445845749901827638811) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_74a31be9adc8623b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P08AtanH1 = N3.frac (117459117132601436444114736544160860682877231566456945821449389949169005678933847808917487917214863) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_917e01643a869e4e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-346001827716601150689 : Int) * (117459117132601436444114736544160860682877231566456945821449389949169005678933847808917487917214863 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-13547023069952812256208101931256748209218580589320872543634422020291692090678689147627789579395813528828708599284496869 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P08AtanDown ^ 2)) * q11EdgeS004G010082P08AtanH1) = N3.frac (-13547023069952812256208101931256748209218580589320872543634422020291692090678689147627789579395813528828708599284496869) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-13547023069952812256208101931256748209218580589320872543634422020291692090678689147627789579395813528828708599284496869 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142010196271710019618819346358234396339924600025017972333142630187715327518835587015482866640828184915445845749901827638811 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082P08AtanDown ^ 2)) * q11EdgeS004G010082P08AtanH1)) = N3.frac (142010196271710019618819346358234396339924600025017972333142630187715327518835587015482866640828184915445845749901827638811) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142010196271710019618819346358234396339924600025017972333142630187715327518835587015482866640828184915445845749901827638811 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142010196271710019618819346358234396339924600025017972333142630187715327518835587015482866640828184915445845749901827638811 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082P08AtanDown ^ 2)) * q11EdgeS004G010082P08AtanH1)) = q11EdgeS004G010082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P08AtanDown ^ 2) 0 5 q11EdgeS004G010082P08AtanH1 q11EdgeS004G010082P08AtanH0 q11EdgeS004G010082P08AtanH1_exact hBridge33
theorem q11EdgeS004G010082P08AtanP0_exact : (q11EdgeS004G010082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G010082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G010082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_101f0741d0e553f4 : q11EdgeS004G010082P08AtanP1 = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P08AtanP1_exact : (q11EdgeS004G010082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G010082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G010082P08AtanP1 = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_101f0741d0e553f4
  have hBridge2 : q11EdgeS004G010082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082P08AtanDown = N3.frac (-18601124367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18601124367 : Int) * (-18601124367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (346001827716601150689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P08AtanDown ^ 2) = (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) := pow_two q11EdgeS004G010082P08AtanDown
  have hBridge10 : (q11EdgeS004G010082P08AtanDown ^ 2) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (346001827716601150689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (346001827716601150689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P08AtanP0 * (q11EdgeS004G010082P08AtanDown ^ 2)) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (346001827716601150689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (346001827716601150689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P08AtanP0 * (q11EdgeS004G010082P08AtanDown ^ 2)) = q11EdgeS004G010082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P08AtanDown ^ 2) 0 q11EdgeS004G010082P08AtanP0 q11EdgeS004G010082P08AtanP1 q11EdgeS004G010082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8275fc24c26e2ec8 : q11EdgeS004G010082P08AtanP2 = N3.frac (119717264783228544250909826774798885174721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P08AtanP2_exact : (q11EdgeS004G010082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G010082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G010082P08AtanP2 = N3.frac (119717264783228544250909826774798885174721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8275fc24c26e2ec8
  have hBridge2 : q11EdgeS004G010082P08AtanP1 = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_101f0741d0e553f4
  have hBridge3 : q11EdgeS004G010082P08AtanDown = N3.frac (-18601124367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18601124367 : Int) * (-18601124367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (346001827716601150689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P08AtanDown ^ 2) = (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) := pow_two q11EdgeS004G010082P08AtanDown
  have hBridge10 : (q11EdgeS004G010082P08AtanDown ^ 2) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (346001827716601150689 : Int) * (346001827716601150689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (119717264783228544250909826774798885174721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P08AtanP1 * (q11EdgeS004G010082P08AtanDown ^ 2)) = N3.frac (119717264783228544250909826774798885174721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119717264783228544250909826774798885174721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (119717264783228544250909826774798885174721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P08AtanP1 * (q11EdgeS004G010082P08AtanDown ^ 2)) = q11EdgeS004G010082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P08AtanDown ^ 2) 1 q11EdgeS004G010082P08AtanP1 q11EdgeS004G010082P08AtanP2 q11EdgeS004G010082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b908c4b291ceb4a0 : q11EdgeS004G010082P08AtanP3 = N3.frac (41422392424229364970366417435006269230015222998026451414532769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P08AtanP3_exact : (q11EdgeS004G010082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G010082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G010082P08AtanP3 = N3.frac (41422392424229364970366417435006269230015222998026451414532769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b908c4b291ceb4a0
  have hBridge2 : q11EdgeS004G010082P08AtanP2 = N3.frac (119717264783228544250909826774798885174721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8275fc24c26e2ec8
  have hBridge3 : q11EdgeS004G010082P08AtanDown = N3.frac (-18601124367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18601124367 : Int) * (-18601124367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (346001827716601150689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P08AtanDown ^ 2) = (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) := pow_two q11EdgeS004G010082P08AtanDown
  have hBridge10 : (q11EdgeS004G010082P08AtanDown ^ 2) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119717264783228544250909826774798885174721 : Int) * (346001827716601150689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (41422392424229364970366417435006269230015222998026451414532769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P08AtanP2 * (q11EdgeS004G010082P08AtanDown ^ 2)) = N3.frac (41422392424229364970366417435006269230015222998026451414532769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41422392424229364970366417435006269230015222998026451414532769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (41422392424229364970366417435006269230015222998026451414532769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P08AtanP2 * (q11EdgeS004G010082P08AtanDown ^ 2)) = q11EdgeS004G010082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P08AtanDown ^ 2) 2 q11EdgeS004G010082P08AtanP2 q11EdgeS004G010082P08AtanP3 q11EdgeS004G010082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_055b0c4348381ebd : q11EdgeS004G010082P08AtanP4 = N3.frac (14332223487177653422290660473785146029927154795287412401127763885082497002697427841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P08AtanP4_exact : (q11EdgeS004G010082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G010082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G010082P08AtanP4 = N3.frac (14332223487177653422290660473785146029927154795287412401127763885082497002697427841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_055b0c4348381ebd
  have hBridge2 : q11EdgeS004G010082P08AtanP3 = N3.frac (41422392424229364970366417435006269230015222998026451414532769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b908c4b291ceb4a0
  have hBridge3 : q11EdgeS004G010082P08AtanDown = N3.frac (-18601124367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18601124367 : Int) * (-18601124367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (346001827716601150689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P08AtanDown ^ 2) = (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) := pow_two q11EdgeS004G010082P08AtanDown
  have hBridge10 : (q11EdgeS004G010082P08AtanDown ^ 2) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41422392424229364970366417435006269230015222998026451414532769 : Int) * (346001827716601150689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14332223487177653422290660473785146029927154795287412401127763885082497002697427841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P08AtanP3 * (q11EdgeS004G010082P08AtanDown ^ 2)) = N3.frac (14332223487177653422290660473785146029927154795287412401127763885082497002697427841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14332223487177653422290660473785146029927154795287412401127763885082497002697427841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14332223487177653422290660473785146029927154795287412401127763885082497002697427841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P08AtanP3 * (q11EdgeS004G010082P08AtanDown ^ 2)) = q11EdgeS004G010082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P08AtanDown ^ 2) 3 q11EdgeS004G010082P08AtanP3 q11EdgeS004G010082P08AtanP4 q11EdgeS004G010082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c9de895a4a7ef88a : q11EdgeS004G010082P08AtanP5 = N3.frac (4958975521806267000528789728346672269548837800482954838043447125788606050010948475013035834761144932449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P08AtanP5_exact : (q11EdgeS004G010082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G010082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G010082P08AtanP5 = N3.frac (4958975521806267000528789728346672269548837800482954838043447125788606050010948475013035834761144932449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9de895a4a7ef88a
  have hBridge2 : q11EdgeS004G010082P08AtanP4 = N3.frac (14332223487177653422290660473785146029927154795287412401127763885082497002697427841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_055b0c4348381ebd
  have hBridge3 : q11EdgeS004G010082P08AtanDown = N3.frac (-18601124367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18601124367 : Int) * (-18601124367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (346001827716601150689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P08AtanDown ^ 2) = (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) := pow_two q11EdgeS004G010082P08AtanDown
  have hBridge10 : (q11EdgeS004G010082P08AtanDown ^ 2) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14332223487177653422290660473785146029927154795287412401127763885082497002697427841 : Int) * (346001827716601150689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4958975521806267000528789728346672269548837800482954838043447125788606050010948475013035834761144932449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P08AtanP4 * (q11EdgeS004G010082P08AtanDown ^ 2)) = N3.frac (4958975521806267000528789728346672269548837800482954838043447125788606050010948475013035834761144932449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4958975521806267000528789728346672269548837800482954838043447125788606050010948475013035834761144932449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4958975521806267000528789728346672269548837800482954838043447125788606050010948475013035834761144932449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P08AtanP4 * (q11EdgeS004G010082P08AtanDown ^ 2)) = q11EdgeS004G010082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P08AtanDown ^ 2) 4 q11EdgeS004G010082P08AtanP4 q11EdgeS004G010082P08AtanP5 q11EdgeS004G010082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2cb14a8ba587fe89 : q11EdgeS004G010082P08AtanP6 = N3.frac (1715814594146854287397726356417281585439883414556428199030227047773510352803286364360527005886457498704173708383054574807361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G010082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P08AtanP6_exact : (q11EdgeS004G010082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G010082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G010082P08AtanP6 = N3.frac (1715814594146854287397726356417281585439883414556428199030227047773510352803286364360527005886457498704173708383054574807361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2cb14a8ba587fe89
  have hBridge2 : q11EdgeS004G010082P08AtanP5 = N3.frac (4958975521806267000528789728346672269548837800482954838043447125788606050010948475013035834761144932449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9de895a4a7ef88a
  have hBridge3 : q11EdgeS004G010082P08AtanDown = N3.frac (-18601124367) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18601124367 : Int) * (-18601124367 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (346001827716601150689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P08AtanDown ^ 2) = (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanDown) := pow_two q11EdgeS004G010082P08AtanDown
  have hBridge10 : (q11EdgeS004G010082P08AtanDown ^ 2) = N3.frac (346001827716601150689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4958975521806267000528789728346672269548837800482954838043447125788606050010948475013035834761144932449 : Int) * (346001827716601150689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1715814594146854287397726356417281585439883414556428199030227047773510352803286364360527005886457498704173708383054574807361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P08AtanP5 * (q11EdgeS004G010082P08AtanDown ^ 2)) = N3.frac (1715814594146854287397726356417281585439883414556428199030227047773510352803286364360527005886457498704173708383054574807361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1715814594146854287397726356417281585439883414556428199030227047773510352803286364360527005886457498704173708383054574807361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1715814594146854287397726356417281585439883414556428199030227047773510352803286364360527005886457498704173708383054574807361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P08AtanP5 * (q11EdgeS004G010082P08AtanDown ^ 2)) = q11EdgeS004G010082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P08AtanDown ^ 2) 5 q11EdgeS004G010082P08AtanP5 q11EdgeS004G010082P08AtanP6 q11EdgeS004G010082P08AtanP5_exact hBridge19
def q11EdgeS004G010082P08AtanSeries : QI := ⟨((-41514683332615734212237363255923450952870749516032640880487161535984925541834332489998137225382887966326799597403186711175832245952051778134836638594243461241 : Rat) / (715 * 2 ^ 520)), ((-41514683330383683998757918041613400614213847257860030529916636280263052394404550317710137752179596945193926439705073280352436342167729948775798111627158781831 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS004G010082P08AtanShifted : QI := ⟨((146650631002364945903073406577563700874929064272284170208044746019738634867884573255586875440447620818980415453505639273294566018215500562445240989336872329465037618573296343 : Rat) / (68187713623046875 * 2 ^ 520)), ((146650631002577810799459897435432538547330772092589442160267984809823769834857716152138659112901305917606236398218715238625431814791693059327423076059912278841429526752967977 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G010082P08AtanPositive : QI := ⟨((220990209925366584914396747451319817911866574160298280980807925137360629437915325952759847993446112359960062427144032291695666843299292582055176479156197945658331103916016343 : Rat) / (68187713623046875 * 2 ^ 520)), ((220990209925579449811953475451511526302797997297219419629948613458906160067128745513405999498114468611956652429863618993207974629451087804323153735094391923051287960708889897 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS004G010082P08AtanValue : QI := ⟨((259542806165 : Rat) / 274877906944), ((519085612331 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d0cc19e77f95d33d : q11EdgeS004G010082P08AtanSeries.lo = N3.frac (-41514683332615734212237363255923450952870749516032640880487161535984925541834332489998137225382887966326799597403186711175832245952051778134836638594243461241) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58766e9cb22410af : q11EdgeS004G010082P08AtanSeries.hi = N3.frac (-41514683330383683998757918041613400614213847257860030529916636280263052394404550317710137752179596945193926439705073280352436342167729948775798111627158781831) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P08AtanSeries_exact : atser q11EdgeS004G010082P08AtanRatio = q11EdgeS004G010082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G010082P08AtanRatio q11EdgeS004G010082P08AtanDown q11EdgeS004G010082P08AtanUp q11EdgeS004G010082P08AtanH0 q11EdgeS004G010082P08AtanP6 q11EdgeS004G010082P08AtanSeries
    q11EdgeS004G010082P08AtanDown_exact q11EdgeS004G010082P08AtanUp_exact q11EdgeS004G010082P08AtanH0_exact q11EdgeS004G010082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P08AtanDown = N3.frac (-18601124367) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082P08AtanUp = N3.frac (-9300562183) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G010082P08AtanH0 = N3.frac (142010196271710019618819346358234396339924600025017972333142630187715327518835587015482866640828184915445845749901827638811) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_74a31be9adc8623b
  have hBridge7 : q11EdgeS004G010082P08AtanP6 = N3.frac (1715814594146854287397726356417281585439883414556428199030227047773510352803286364360527005886457498704173708383054574807361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2cb14a8ba587fe89
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-18601124367 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18601124366 rfl
  have hBridge11 : q11EdgeS004G010082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-18601124367 : Int) * (142010196271710019618819346358234396339924600025017972333142630187715327518835587015482866640828184915445845749901827638811 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (-2641549322232157798689668595315166540856107092468090614778951220071181362769998289100447156943720587491081556047422273950121367007637 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanH0) = N3.frac (-2641549322232157798689668595315166540856107092468090614778951220071181362769998289100447156943720587491081556047422273950121367007637) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G010082P08AtanDown) = N3.frac (18601124367) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-18601124367) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (18601124367 : Int) * (1715814594146854287397726356417281585439883414556428199030227047773510352803286364360527005886457498704173708383054574807361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (31916080656439266861712268748751623318826207796144739069467082107882316520655976749785439262156137014456076491604788621340027028065487 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G010082P08AtanDown) * q11EdgeS004G010082P08AtanP6) = N3.frac (31916080656439266861712268748751623318826207796144739069467082107882316520655976749785439262156137014456076491604788621340027028065487) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31916080656439266861712268748751623318826207796144739069467082107882316520655976749785439262156137014456076491604788621340027028065487 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (31916080656439266861712268748751623318826207796144739069467082107882316520655976749785439262156137014456076491604788621340027028065487 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G010082P08AtanDown) * q11EdgeS004G010082P08AtanP6) / (13 : Rat)) = N3.frac (31916080656439266861712268748751623318826207796144739069467082107882316520655976749785439262156137014456076491604788621340027028065487) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-2641549322232157798689668595315166540856107092468090614778951220071181362769998289100447156943720587491081556047422273950121367007637 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (31916080656439266861712268748751623318826207796144739069467082107882316520655976749785439262156137014456076491604788621340027028065487 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-41514683332615734212237363255923450952870749516032640880487161535984925541834332489998137225382887966326799597403186711175832245952051778134836638594243461241 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanH0) - (((-q11EdgeS004G010082P08AtanDown) * q11EdgeS004G010082P08AtanP6) / (13 : Rat))) = N3.frac (-41514683332615734212237363255923450952870749516032640880487161535984925541834332489998137225382887966326799597403186711175832245952051778134836638594243461241) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-2641549322232157798689668595315166540856107092468090614778951220071181362769998289100447156943720587491081556047422273950121367007637 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (31916080656439266861712268748751623318826207796144739069467082107882316520655976749785439262156137014456076491604788621340027028065487 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-41514683332615734212233852487051242633515961166470278201922090653127349620536691110966270170565615808884323199084349536104242077537975251386489235621156257671 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanH0) + (((-q11EdgeS004G010082P08AtanDown) * q11EdgeS004G010082P08AtanP6) / (13 : Rat))) = N3.frac (-41514683332615734212233852487051242633515961166470278201922090653127349620536691110966270170565615808884323199084349536104242077537975251386489235621156257671) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-9300562183 : Int) * 1099511627776 - (-18601124367 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G010082P08AtanUp - q11EdgeS004G010082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-41514683332615734212233852487051242633515961166470278201922090653127349620536691110966270170565615808884323199084349536104242077537975251386489235621156257671 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-41514683330383683998757918041613400614213847257860030529916636280263052394404550317710137752179596945193926439705073280352436342167729948775798111627158781831 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanH0) + (((-q11EdgeS004G010082P08AtanDown) * q11EdgeS004G010082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G010082P08AtanUp - q11EdgeS004G010082P08AtanDown)) = N3.frac (-41514683330383683998757918041613400614213847257860030529916636280263052394404550317710137752179596945193926439705073280352436342167729948775798111627158781831) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G010082P08AtanSeries.lo = N3.frac (-41514683332615734212237363255923450952870749516032640880487161535984925541834332489998137225382887966326799597403186711175832245952051778134836638594243461241) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0cc19e77f95d33d
  have hBridge53 : q11EdgeS004G010082P08AtanSeries.hi = N3.frac (-41514683330383683998757918041613400614213847257860030529916636280263052394404550317710137752179596945193926439705073280352436342167729948775798111627158781831) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58766e9cb22410af
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-41514683332615734212237363255923450952870749516032640880487161535984925541834332489998137225382887966326799597403186711175832245952051778134836638594243461241 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-41514683332615734212237363255923450952870749516032640880487161535984925541834332489998137225382887966326799597403186711175832245952051778134836638594243461241 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanH0) - (((-q11EdgeS004G010082P08AtanDown) * q11EdgeS004G010082P08AtanP6) / (13 : Rat))) = q11EdgeS004G010082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-41514683330383683998757918041613400614213847257860030529916636280263052394404550317710137752179596945193926439705073280352436342167729948775798111627158781831 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-41514683330383683998757918041613400614213847257860030529916636280263052394404550317710137752179596945193926439705073280352436342167729948775798111627158781831 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G010082P08AtanDown * q11EdgeS004G010082P08AtanH0) + (((-q11EdgeS004G010082P08AtanDown) * q11EdgeS004G010082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G010082P08AtanUp - q11EdgeS004G010082P08AtanDown)) = q11EdgeS004G010082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_93e34df9be0846f8 : q11EdgeS004G010082P08AtanShifted.lo = N3.frac (146650631002364945903073406577563700874929064272284170208044746019738634867884573255586875440447620818980415453505639273294566018215500562445240989336872329465037618573296343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e0c83c5a5347004 : q11EdgeS004G010082P08AtanShifted.hi = N3.frac (146650631002577810799459897435432538547330772092589442160267984809823769834857716152138659112901305917606236398218715238625431814791693059327423076059912278841429526752967977) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P08AtanShifted_exact : atanS q11EdgeS004G010082P08AtanReduced = q11EdgeS004G010082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G010082P08AtanReduced q11EdgeS004G010082P08AtanRatio q11EdgeS004G010082P08AtanIndex q11EdgeS004G010082P08AtanSeries q11EdgeS004G010082P08AtanShifted
    q11EdgeS004G010082P08AtanIndex_exact q11EdgeS004G010082P08AtanRatio_exact q11EdgeS004G010082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G010082P08AtanSeries.lo = N3.frac (-41514683332615734212237363255923450952870749516032640880487161535984925541834332489998137225382887966326799597403186711175832245952051778134836638594243461241) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0cc19e77f95d33d
  have hBridge9 : q11EdgeS004G010082P08AtanSeries.hi = N3.frac (-41514683330383683998757918041613400614213847257860030529916636280263052394404550317710137752179596945193926439705073280352436342167729948775798111627158781831) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58766e9cb22410af
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((643501108793284386802 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-41514683332615734212237363255923450952870749516032640880487161535984925541834332489998137225382887966326799597403186711175832245952051778134836638594243461241 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (146650631002364945903073406577563700874929064272284170208044746019738634867884573255586875440447620818980415453505639273294566018215500562445240989336872329465037618573296343 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G010082P08AtanSeries.lo) = N3.frac (146650631002364945903073406577563700874929064272284170208044746019738634867884573255586875440447620818980415453505639273294566018215500562445240989336872329465037618573296343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((643501108793284386803 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-41514683330383683998757918041613400614213847257860030529916636280263052394404550317710137752179596945193926439705073280352436342167729948775798111627158781831 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (146650631002577810799459897435432538547330772092589442160267984809823769834857716152138659112901305917606236398218715238625431814791693059327423076059912278841429526752967977 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G010082P08AtanSeries.hi) = N3.frac (146650631002577810799459897435432538547330772092589442160267984809823769834857716152138659112901305917606236398218715238625431814791693059327423076059912278841429526752967977) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G010082P08AtanShifted.lo = N3.frac (146650631002364945903073406577563700874929064272284170208044746019738634867884573255586875440447620818980415453505639273294566018215500562445240989336872329465037618573296343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93e34df9be0846f8
  have hBridge21 : q11EdgeS004G010082P08AtanShifted.hi = N3.frac (146650631002577810799459897435432538547330772092589442160267984809823769834857716152138659112901305917606236398218715238625431814791693059327423076059912278841429526752967977) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e0c83c5a5347004
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (146650631002364945903073406577563700874929064272284170208044746019738634867884573255586875440447620818980415453505639273294566018215500562445240989336872329465037618573296343 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (146650631002364945903073406577563700874929064272284170208044746019738634867884573255586875440447620818980415453505639273294566018215500562445240989336872329465037618573296343 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G010082P08AtanSeries.lo) = q11EdgeS004G010082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (146650631002577810799459897435432538547330772092589442160267984809823769834857716152138659112901305917606236398218715238625431814791693059327423076059912278841429526752967977 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (146650631002577810799459897435432538547330772092589442160267984809823769834857716152138659112901305917606236398218715238625431814791693059327423076059912278841429526752967977 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G010082P08AtanSeries.hi) = q11EdgeS004G010082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G010082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_426ea0466265da59 : q11EdgeS004G010082P08AtanPositive.lo = N3.frac (220990209925366584914396747451319817911866574160298280980807925137360629437915325952759847993446112359960062427144032291695666843299292582055176479156197945658331103916016343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76381c499b87477b : q11EdgeS004G010082P08AtanPositive.hi = N3.frac (220990209925579449811953475451511526302797997297219419629948613458906160067128745513405999498114468611956652429863618993207974629451087804323153735094391923051287960708889897) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P08AtanPositive_exact : atanP q11EdgeS004G010082P08AtanMagnitude = q11EdgeS004G010082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G010082P08AtanMagnitude q11EdgeS004G010082P08AtanReduced q11EdgeS004G010082P08AtanShifted q11EdgeS004G010082P08AtanPositive
    q11EdgeS004G010082P08AtanReduced_exact q11EdgeS004G010082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P08AtanMagnitude = N3.frac (79129706609327024479) (57281789493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt7 : (1 : Int) * 57281789493750000000 < (79129706609327024479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21847917115577024478 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G010082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G010082P08AtanShifted.lo = N3.frac (146650631002364945903073406577563700874929064272284170208044746019738634867884573255586875440447620818980415453505639273294566018215500562445240989336872329465037618573296343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93e34df9be0846f8
  have hBridge24 : q11EdgeS004G010082P08AtanShifted.hi = N3.frac (146650631002577810799459897435432538547330772092589442160267984809823769834857716152138659112901305917606236398218715238625431814791693059327423076059912278841429526752967977) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e0c83c5a5347004
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (146650631002577810799459897435432538547330772092589442160267984809823769834857716152138659112901305917606236398218715238625431814791693059327423076059912278841429526752967977 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (220990209925366584914396747451319817911866574160298280980807925137360629437915325952759847993446112359960062427144032291695666843299292582055176479156197945658331103916016343 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082P08AtanShifted.hi) = N3.frac (220990209925366584914396747451319817911866574160298280980807925137360629437915325952759847993446112359960062427144032291695666843299292582055176479156197945658331103916016343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (146650631002364945903073406577563700874929064272284170208044746019738634867884573255586875440447620818980415453505639273294566018215500562445240989336872329465037618573296343 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (220990209925579449811953475451511526302797997297219419629948613458906160067128745513405999498114468611956652429863618993207974629451087804323153735094391923051287960708889897 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082P08AtanShifted.lo) = N3.frac (220990209925579449811953475451511526302797997297219419629948613458906160067128745513405999498114468611956652429863618993207974629451087804323153735094391923051287960708889897) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G010082P08AtanPositive.lo = N3.frac (220990209925366584914396747451319817911866574160298280980807925137360629437915325952759847993446112359960062427144032291695666843299292582055176479156197945658331103916016343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_426ea0466265da59
  have hBridge46 : q11EdgeS004G010082P08AtanPositive.hi = N3.frac (220990209925579449811953475451511526302797997297219419629948613458906160067128745513405999498114468611956652429863618993207974629451087804323153735094391923051287960708889897) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76381c499b87477b
  have hInt47 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (220990209925366584914396747451319817911866574160298280980807925137360629437915325952759847993446112359960062427144032291695666843299292582055176479156197945658331103916016343 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (220990209925366584914396747451319817911866574160298280980807925137360629437915325952759847993446112359960062427144032291695666843299292582055176479156197945658331103916016343 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082P08AtanShifted.hi) = q11EdgeS004G010082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (220990209925579449811953475451511526302797997297219419629948613458906160067128745513405999498114468611956652429863618993207974629451087804323153735094391923051287960708889897 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (220990209925579449811953475451511526302797997297219419629948613458906160067128745513405999498114468611956652429863618993207974629451087804323153735094391923051287960708889897 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082P08AtanShifted.lo) = q11EdgeS004G010082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G010082P08AtanValue_exact : atanI q11EdgeS004G010082P08AtanArgument = q11EdgeS004G010082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G010082P08AtanArgument q11EdgeS004G010082P08AtanMagnitude q11EdgeS004G010082P08AtanPositive q11EdgeS004G010082P08AtanValue
    q11EdgeS004G010082P08AtanMagnitude_exact q11EdgeS004G010082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P08AtanArgument = N3.frac (79129706609327024479) (57281789493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt7 : (0 : Int) * 57281789493750000000 ≤ (79129706609327024479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79129706609327024479 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G010082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082P08AtanPositive.lo = N3.frac (220990209925366584914396747451319817911866574160298280980807925137360629437915325952759847993446112359960062427144032291695666843299292582055176479156197945658331103916016343) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_426ea0466265da59
  have hBridge10 : q11EdgeS004G010082P08AtanPositive.hi = N3.frac (220990209925579449811953475451511526302797997297219419629948613458906160067128745513405999498114468611956652429863618993207974629451087804323153735094391923051287960708889897) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76381c499b87477b
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1038171224660 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (220990209925366584914396747451319817911866574160298280980807925137360629437915325952759847993446112359960062427144032291695666843299292582055176479156197945658331103916016343 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9083056176752436829837206624812861517750683674794875366673629855313707555398547557496533653520629129625337565681939680119045946932444404418552137389384002270137289348743168 rfl
  have hInt13 : (220990209925366584914396747451319817911866574160298280980807925137360629437915325952759847993446112359960062427144032291695666843299292582055176479156197945658331103916016343 : Int) * 1099511627776 < ((1038171224660 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 224964372287821706876105856698360477865739222617284257081381702963559858887535683116657277947781518106663060349438605397039987896098361198894437585250999997729862710651256831 rfl
  have hBridge14 : (rdn q11EdgeS004G010082P08AtanPositive.lo) = N3.frac (1038171224660) 1099511627776 := root129_rdn_cert (1038171224660 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1038171224662 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (220990209925579449811953475451511526302797997297219419629948613458906160067128745513405999498114468611956652429863618993207974629451087804323153735094391923051287960708889897 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9083057721147781915156676272966332198650058442779702974217971260552580741753108131158767723255605784837980708321569453039287964385033956654984547718738412343061524430979071 rfl
  have hInt17 : (220990209925579449811953475451511526302797997297219419629948613458906160067128745513405999498114468611956652429863618993207974629451087804323153735094391923051287960708889897 : Int) * 1099511627776 ≤ (1038171224662 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 224964370743426361790786387050207007184839847849299429473837361558320985701181122542995043878046541451450417206798975624119745878645771646658005174921645587656938475569020928 rfl
  have hBridge18 : (rup q11EdgeS004G010082P08AtanPositive.hi) = N3.frac (1038171224662) 1099511627776 := root129_rup_cert (1038171224662 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G010082P08AtanValue.lo = N3.frac (259542806165) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G010082P08AtanValue.hi = N3.frac (519085612331) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1038171224660 : Int) * 274877906944 = (259542806165 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G010082P08AtanPositive.lo) = q11EdgeS004G010082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1038171224662 : Int) * 549755813888 = (519085612331 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G010082P08AtanPositive.hi) = q11EdgeS004G010082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G010082P08 : EV := ⟨⟨((-96274991673 : Rat) / 549755813888), ((-192549983339 : Rat) / 1099511627776)⟩, ⟨((34597147385 : Rat) / 274877906944), ((138388589545 : Rat) / 1099511627776)⟩, ⟨((259542806165 : Rat) / 274877906944), ((519085612331 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G010082P08AtU_exact : edge q11EdgeS004G010082P08U q11EdgeS004G010082Y = q11EdgeS004G010082P08 := by
  refine q11Edge082_exact q11EdgeS004G010082P08U q11EdgeS004G010082Y q11EdgeS004G010082P08LogArgument q11EdgeS004G010082P08AtanArgument q11EdgeS004G010082P08LogValue q11EdgeS004G010082P08AtanValue q11EdgeS004G010082P08
    q11EdgeS004G010082P08LogArgument_exact q11EdgeS004G010082P08AtanArgument_exact q11EdgeS004G010082P08LogValue_exact q11EdgeS004G010082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P08U = N3.frac (79129706609327024479) (86133886866642605000) := rfl
  have hBridge5 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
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
  have hInt17 : 0 < (86133886866642605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86133886866642604999 rfl
  have hInt18 : (0 : Int) * 86133886866642605000 ≤ (79129706609327024479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79129706609327024479 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G010082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17226777373328521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17226777373328520 rfl
  have hInt22 : (0 : Int) * 17226777373328521 ≤ (11456357898750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11456357898750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G010082P08LogValue.lo = N3.frac (34597147385) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G010082P08LogValue.hi = N3.frac (138388589545) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (34597147385 : Int) * (274877906944 : Int) = (34597147385 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P08LogValue.lo) = N3.frac (34597147385) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (138388589545 : Int) * (1099511627776 : Int) = (138388589545 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P08LogValue.hi) = N3.frac (138388589545) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G010082P08AtanValue.lo = N3.frac (259542806165) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G010082P08AtanValue.hi = N3.frac (519085612331) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((34597147385 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-240280759559 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P08LogValue.lo) - (1 : Rat)) = N3.frac (-240280759559) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1392723678756118218523279360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79129706609327024479 : Int) * (-240280759559 : Int) * (1392723678756118218523279360000 : Int) = (-1118432118104112936214088602633 : Int) * 86133886866642605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P08LogValue.lo) - (1 : Rat))) = N3.frac (-1118432118104112936214088602633) (1392723678756118218523279360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (295953781735675121436196864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11456357898750000 : Int) * (259542806165 : Int) * (295953781735675121436196864 : Int) = (185838454842008621612109375 : Int) * 17226777373328521 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G010082Y * q11EdgeS004G010082P08AtanValue.lo) = N3.frac (185838454842008621612109375) (295953781735675121436196864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1392723678756118218523279360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (295953781735675121436196864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (23676302538854009714895749120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1118432118104112936214088602633 : Int) * 295953781735675121436196864 + (185838454842008621612109375 : Int) * 1392723678756118218523279360000) * (23676302538854009714895749120000 : Int) = (-4146269620409230186670756244761 : Int) * 1392723678756118218523279360000 * 295953781735675121436196864 := rfl
  have hBridge57 : ((q11EdgeS004G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P08AtanValue.lo)) = N3.frac (-4146269620409230186670756244761) (23676302538854009714895749120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((138388589545 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-961123038231 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P08LogValue.hi) - (1 : Rat)) = N3.frac (-961123038231) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (94705210155416038859582996480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (79129706609327024479 : Int) * (-961123038231 : Int) * (94705210155416038859582996480000 : Int) = (-76053384030684031129511389856649 : Int) * 86133886866642605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P08LogValue.hi) - (1 : Rat))) = N3.frac (-76053384030684031129511389856649) (94705210155416038859582996480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11456357898750000 : Int) * (519085612331 : Int) * (591907563471350242872393728 : Int) = (371676909684733265592890625 : Int) * 17226777373328521 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G010082Y * q11EdgeS004G010082P08AtanValue.hi) = N3.frac (371676909684733265592890625) (591907563471350242872393728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (94705210155416038859582996480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (94705210155416038859582996480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-76053384030684031129511389856649 : Int) * 591907563471350242872393728 + (371676909684733265592890625 : Int) * 94705210155416038859582996480000) * (94705210155416038859582996480000 : Int) = (-16585078481126708634648889856649 : Int) * 94705210155416038859582996480000 * 591907563471350242872393728 := rfl
  have hBridge77 : ((q11EdgeS004G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P08AtanValue.hi)) = N3.frac (-16585078481126708634648889856649) (94705210155416038859582996480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (23676302538854009714895749120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-192549983346 : Int) * 23676302538854009714895749120000 ≤ (-4146269620409230186670756244761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16866774727059164328109973438464 rfl
  have hInt80 : (-4146269620409230186670756244761 : Int) * 1099511627776 < ((-192549983346 : Int)+1) * 23676302538854009714895749120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6809527811794845386785775681535 rfl
  have hBridge81 : (rdn ((q11EdgeS004G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P08AtanValue.lo))) = N3.frac (-192549983346) 1099511627776 := root129_rdn_cert (-192549983346 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (94705210155416038859582996480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-192549983339 : Int)-1) * 94705210155416038859582996480000 < (-16585078481126708634648889856649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60219987789423211055801356517375 rfl
  have hInt84 : (-16585078481126708634648889856649 : Int) * 1099511627776 ≤ (-192549983339 : Int) * 94705210155416038859582996480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34485222365992827803781639962624 rfl
  have hBridge85 : (rup ((q11EdgeS004G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P08AtanValue.hi))) = N3.frac (-192549983339) 1099511627776 := root129_rup_cert (-192549983339 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G010082P08.g.lo = N3.frac (-96274991673) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-192549983346 : Int) * 549755813888 = (-96274991673 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P08AtanValue.lo))) = q11EdgeS004G010082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G010082P08.g.hi = N3.frac (-192549983339) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-192549983339 : Int) * 1099511627776 = (-192549983339 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P08AtanValue.hi))) = q11EdgeS004G010082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G010082P08.l.lo = N3.frac (34597147385) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (34597147385 : Int) * 274877906944 = (34597147385 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P08LogValue.lo) = q11EdgeS004G010082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G010082P08.l.hi = N3.frac (138388589545) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (138388589545 : Int) * 1099511627776 = (138388589545 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P08LogValue.hi) = q11EdgeS004G010082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G010082P08.a.lo = N3.frac (259542806165) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (259542806165 : Int) * 274877906944 = (259542806165 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G010082P08AtanValue.lo = q11EdgeS004G010082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G010082P08.a.hi = N3.frac (519085612331) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (519085612331 : Int) * 549755813888 = (519085612331 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G010082P08AtanValue.hi = q11EdgeS004G010082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G010082P08_exact : edge (q11EdgeS004G010082X - pinnedEdge 8) q11EdgeS004G010082Y = q11EdgeS004G010082P08 := by
  rw [q11EdgeS004G010082P08U_exact]
  exact q11EdgeS004G010082P08AtU_exact

end Li2Lean.P0.Q11Data
end
