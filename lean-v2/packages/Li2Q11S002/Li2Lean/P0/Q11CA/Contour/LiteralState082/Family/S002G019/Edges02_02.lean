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
def q11EdgeS002G019082P02U : Rat := ((2378248053668731608221 : Rat) / 1257308437913362645000)
def q11EdgeS002G019082P02LogArgument : Rat := ((5703971528855941408215131051259845034784841 : Rat) / 1580824508048140089032503051281396025000000)
def q11EdgeS002G019082P02AtanArgument : Rat := ((2378248053668731608221 : Rat) / 218878331675000000000)
theorem q11EdgeS002G019082P02U_exact : q11EdgeS002G019082X - pinnedEdge 2 = q11EdgeS002G019082P02U := by
  have hBridge1 : q11EdgeS002G019082X = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006902272625412930721 : Int) * 32 - (16 : Int) * 1257308437913362645000) * (1257308437913362645000 : Int) = (2378248053668731608221 : Int) * 1257308437913362645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G019082X - pinnedEdge 2) = N3.frac (2378248053668731608221) (1257308437913362645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G019082P02U = N3.frac (2378248053668731608221) (1257308437913362645000) := rfl
  have hInt9 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2378248053668731608221 : Int) * 1257308437913362645000 = (2378248053668731608221 : Int) * 1257308437913362645000 := rfl
  have hBridge12 : (q11EdgeS002G019082X - pinnedEdge 2) = q11EdgeS002G019082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G019082P02LogArgument_exact : q11EdgeS002G019082P02U ^ 2 + q11EdgeS002G019082Y ^ 2 = q11EdgeS002G019082P02LogArgument := by
  have hBridge1 : q11EdgeS002G019082P02U = N3.frac (2378248053668731608221) (1257308437913362645000) := rfl
  have hInt2 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378248053668731608221 : Int) * (2378248053668731608221 : Int) * (1580824508048140089032503051281396025000000 : Int) = (5656063804779110099909506051259845034784841 : Int) * 1257308437913362645000 * 1257308437913362645000 := rfl
  have hBridge6 : (q11EdgeS002G019082P02U * q11EdgeS002G019082P02U) = N3.frac (5656063804779110099909506051259845034784841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P02U ^ 2) = (q11EdgeS002G019082P02U * q11EdgeS002G019082P02U) := pow_two q11EdgeS002G019082P02U
  have hBridge8 : (q11EdgeS002G019082P02U ^ 2) = N3.frac (5656063804779110099909506051259845034784841) (1580824508048140089032503051281396025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5656063804779110099909506051259845034784841 : Int) * 63232980321925603561300122051255841 + (1916308963073252332225000000000000 : Int) * 1580824508048140089032503051281396025000000) * (1580824508048140089032503051281396025000000 : Int) = (5703971528855941408215131051259845034784841 : Int) * 1580824508048140089032503051281396025000000 * 63232980321925603561300122051255841 := rfl
  have hBridge21 : ((q11EdgeS002G019082P02U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = N3.frac (5703971528855941408215131051259845034784841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G019082P02LogArgument = N3.frac (5703971528855941408215131051259845034784841) (1580824508048140089032503051281396025000000) := rfl
  have hInt23 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5703971528855941408215131051259845034784841 : Int) * 1580824508048140089032503051281396025000000 = (5703971528855941408215131051259845034784841 : Int) * 1580824508048140089032503051281396025000000 := rfl
  have hBridge26 : ((q11EdgeS002G019082P02U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = q11EdgeS002G019082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G019082P02AtanArgument_exact : q11EdgeS002G019082P02U / q11EdgeS002G019082Y = q11EdgeS002G019082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G019082P02U = N3.frac (2378248053668731608221) (1257308437913362645000) := rfl
  have hBridge2 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43775666335000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2378248053668731608221 : Int) * 251461687582672529 * (218878331675000000000 : Int) = (2378248053668731608221 : Int) * 1257308437913362645000 * (43775666335000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G019082P02U / q11EdgeS002G019082Y) = N3.frac (2378248053668731608221) (218878331675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G019082P02AtanArgument = N3.frac (2378248053668731608221) (218878331675000000000) := rfl
  have hInt10 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2378248053668731608221 : Int) * 218878331675000000000 = (2378248053668731608221 : Int) * 218878331675000000000 := rfl
  have hBridge13 : (q11EdgeS002G019082P02U / q11EdgeS002G019082Y) = q11EdgeS002G019082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G019082P02LogK : Int := 2
def q11EdgeS002G019082P02LogDown : Rat := ((61988844553 : Rat) / 68719476736)
def q11EdgeS002G019082P02LogUp : Rat := ((991821512849 : Rat) / 1099511627776)
def q11EdgeS002G019082P02LogY : Rat := ((-6730632183 : Rat) / 130708321289)
theorem q11EdgeS002G019082P02LogK_exact : logRed q11EdgeS002G019082P02LogArgument = q11EdgeS002G019082P02LogK := by
  have hBridge1 : q11EdgeS002G019082P02LogArgument = N3.frac (5703971528855941408215131051259845034784841) (1580824508048140089032503051281396025000000) := rfl
  have hInt2 : (1580824508048140089032503051281396025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-478701998737489078802806086105973050903239 : Int) * 5703971528855941408215131051259845034784841 + (1727264827755263920810917158261732228507243 : Int) * 1580824508048140089032503051281396025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G019082P02LogArgument.num = (5703971528855941408215131051259845034784841 : Int) ∧ q11EdgeS002G019082P02LogArgument.den = (1580824508048140089032503051281396025000000 : Nat) := N3.canonical hInt2 (-478701998737489078802806086105973050903239) (1727264827755263920810917158261732228507243) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5703971528855941408215131051259845034784841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5703971528855941408215131051259845034784841 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5703971528855941408215131051259845034784841 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1580824508048140089032503051281396025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1580824508048140089032503051281396025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1580824508048140089032503051281396025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6323298032192560356130012205125584100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5703971528855941408215131051259845034784841 : Int) * 1 * (6323298032192560356130012205125584100000000 : Int) = (5703971528855941408215131051259845034784841 : Int) * 1580824508048140089032503051281396025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G019082P02LogArgument / pow2z (2 : Int)) = N3.frac (5703971528855941408215131051259845034784841) (6323298032192560356130012205125584100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6323298032192560356130012205125584100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6323298032192560356130012205125584099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5703971528855941408215131051259845034784841 : Int) * 3 ≤ (4 : Int) * 6323298032192560356130012205125584100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8181277542202417199874655666722801295645477 rfl
  have hBridge42 : (q11EdgeS002G019082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6323298032192560356130012205125584100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6323298032192560356130012205125584099999999 rfl
  have hInt45 : (2 : Int) * 6323298032192560356130012205125584100000000 ≤ (5703971528855941408215131051259845034784841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4465318522182703512385368743528366904354523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G019082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G019082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G019082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5703971528855941408215131051259845034784841 : Int) - (Nat.log2 1580824508048140089032503051281396025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G019082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G019082P02LogDown_exact : rdn (q11EdgeS002G019082P02LogArgument / pow2z q11EdgeS002G019082P02LogK) = q11EdgeS002G019082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G019082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G019082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P02LogArgument = N3.frac (5703971528855941408215131051259845034784841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6323298032192560356130012205125584100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5703971528855941408215131051259845034784841 : Int) * 1 * (6323298032192560356130012205125584100000000 : Int) = (5703971528855941408215131051259845034784841 : Int) * 1580824508048140089032503051281396025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P02LogArgument / pow2z q11EdgeS002G019082P02LogK) = N3.frac (5703971528855941408215131051259845034784841) (6323298032192560356130012205125584100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6323298032192560356130012205125584100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (991821512848 : Int) * 6323298032192560356130012205125584100000000 ≤ (5703971528855941408215131051259845034784841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2348873888082085099512987850137353039343616 rfl
  have hInt18 : (5703971528855941408215131051259845034784841 : Int) * 1099511627776 < ((991821512848 : Int)+1) * 6323298032192560356130012205125584100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3974424144110475256617024354988231060656383 rfl
  have hBridge19 : (rdn (q11EdgeS002G019082P02LogArgument / pow2z q11EdgeS002G019082P02LogK)) = N3.frac (991821512848) 1099511627776 := root129_rdn_cert (991821512848 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082P02LogDown = N3.frac (61988844553) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (991821512848 : Int) * 68719476736 = (61988844553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G019082P02LogArgument / pow2z q11EdgeS002G019082P02LogK)) = q11EdgeS002G019082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082P02LogUp_exact : rup (q11EdgeS002G019082P02LogArgument / pow2z q11EdgeS002G019082P02LogK) = q11EdgeS002G019082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G019082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G019082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P02LogArgument = N3.frac (5703971528855941408215131051259845034784841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6323298032192560356130012205125584100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5703971528855941408215131051259845034784841 : Int) * 1 * (6323298032192560356130012205125584100000000 : Int) = (5703971528855941408215131051259845034784841 : Int) * 1580824508048140089032503051281396025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P02LogArgument / pow2z q11EdgeS002G019082P02LogK) = N3.frac (5703971528855941408215131051259845034784841) (6323298032192560356130012205125584100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6323298032192560356130012205125584100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((991821512849 : Int)-1) * 6323298032192560356130012205125584100000000 < (5703971528855941408215131051259845034784841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2348873888082085099512987850137353039343615 rfl
  have hInt18 : (5703971528855941408215131051259845034784841 : Int) * 1099511627776 ≤ (991821512849 : Int) * 6323298032192560356130012205125584100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3974424144110475256617024354988231060656384 rfl
  have hBridge19 : (rup (q11EdgeS002G019082P02LogArgument / pow2z q11EdgeS002G019082P02LogK)) = N3.frac (991821512849) 1099511627776 := root129_rup_cert (991821512849 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082P02LogUp = N3.frac (991821512849) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (991821512849 : Int) * 1099511627776 = (991821512849 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G019082P02LogArgument / pow2z q11EdgeS002G019082P02LogK)) = q11EdgeS002G019082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082P02LogY_exact : logCoordinate q11EdgeS002G019082P02LogDown = q11EdgeS002G019082P02LogY := by
  have hBridge1 : q11EdgeS002G019082P02LogDown = N3.frac (61988844553) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((61988844553 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-6730632183 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G019082P02LogDown - (1 : Rat)) = N3.frac (-6730632183) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((61988844553 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (130708321289 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G019082P02LogDown + (1 : Rat)) = N3.frac (130708321289) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6730632183 : Int) * 68719476736 * (130708321289 : Int) = (-6730632183 : Int) * 68719476736 * (130708321289 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G019082P02LogDown - (1 : Rat)) / (q11EdgeS002G019082P02LogDown + (1 : Rat))) = N3.frac (-6730632183) (130708321289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G019082P02LogDown = ((q11EdgeS002G019082P02LogDown - (1 : Rat)) / (q11EdgeS002G019082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G019082P02LogDown = N3.frac (-6730632183) (130708321289) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G019082P02LogY = N3.frac (-6730632183) (130708321289) := rfl
  have hInt23 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6730632183 : Int) * 130708321289 = (-6730632183 : Int) * 130708321289 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G019082P02LogDown = q11EdgeS002G019082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G019082P02LogH0 : Rat := ((7284280679150892599947786934524472709676766410765405457909214785147467510877401444971280923668419184579519873276 : Rat) / 7277837828535183780905383907081582002402280398848940338100698207148429955564017031477755865124165023099131458005)
def q11EdgeS002G019082P02LogH1 : Rat := ((426665572332434094236957120997107051902742605293846781729693762987721388070648407415852517 : Rat) / 1277959688455287720157514841640349017006320300312312958761295486249722062598228011048107215)
def q11EdgeS002G019082P02LogH2 : Rat := ((4996235365577749749679013319588113932454740533876130400584429651936 : Rat) / 24933854803739571098875792674330648039138979242330426230965345018805)
def q11EdgeS002G019082P02LogH3 : Rat := ((41784151605832514914068323282971365817945715 : Rat) / 291885786847674116087224580299419651188353441)
def q11EdgeS002G019082P02LogH4 : Rat := ((17121730043847134086012 : Rat) / 153761987287696055593689)
def q11EdgeS002G019082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082P02LogP1 : Rat := ((45301409582835345489 : Rat) / 17084665254188450621521)
def q11EdgeS002G019082P02LogP2 : Rat := ((2052217710191806071004027953281992649121 : Rat) / 291885786847674116087224580299419651188353441)
def q11EdgeS002G019082P02LogP3 : Rat := ((92968355042547493409522278809580738594547648581796387165169 : Rat) / 4986770960747914219775158534866129607827795848466085246193069003761)
def q11EdgeS002G019082P02LogP4 : Rat := ((4211597530024899731636756862994718090018261620385203142535529612784279422072641 : Rat) / 85197312563685848010500989442689934467088020020820863917419699083314804173215200736540481)
def q11EdgeS002G019082P02LogP5 : Rat := ((190791304705715664399548447945173258730634444312024538944486162863496184194312225842789969689666449 : Rat) / 1455567565707036756181076781416316400480456079769788067620139641429685991112803406295551173024833004619826291601)
def q11EdgeS002G019082P02LogP6 : Rat := ((8643115039317165945123544388989500763338080173500059195522949031475379934251593677929745375828269063467223916086798561 : Rat) / 24867884614958675424051012302275009373835723980436878009059761918503240027259699556115522664893389015954558112919116860625265032145121)
theorem q11EdgeS002G019082P02LogH6_exact : hsum (q11EdgeS002G019082P02LogY ^ 2) 6 0 = q11EdgeS002G019082P02LogH6 := by
  have hBridge1 : q11EdgeS002G019082P02LogY = N3.frac (-6730632183) (130708321289) := rfl
  have hInt2 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6730632183 : Int) * (-6730632183 : Int) * (17084665254188450621521 : Int) = (45301409582835345489 : Int) * 130708321289 * 130708321289 := rfl
  have hBridge6 : (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) = N3.frac (45301409582835345489) (17084665254188450621521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P02LogY ^ 2) = (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) := pow_two q11EdgeS002G019082P02LogY
  have hBridge8 : (q11EdgeS002G019082P02LogY ^ 2) = N3.frac (45301409582835345489) (17084665254188450621521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G019082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G019082P02LogH5_exact : hsum (q11EdgeS002G019082P02LogY ^ 2) 5 1 = q11EdgeS002G019082P02LogH5 := by
  have hBridge1 : q11EdgeS002G019082P02LogY = N3.frac (-6730632183) (130708321289) := rfl
  have hInt2 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6730632183 : Int) * (-6730632183 : Int) * (17084665254188450621521 : Int) = (45301409582835345489 : Int) * 130708321289 * 130708321289 := rfl
  have hBridge6 : (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) = N3.frac (45301409582835345489) (17084665254188450621521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P02LogY ^ 2) = (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) := pow_two q11EdgeS002G019082P02LogY
  have hBridge8 : (q11EdgeS002G019082P02LogY ^ 2) = N3.frac (45301409582835345489) (17084665254188450621521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45301409582835345489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 17084665254188450621521 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G019082P02LogY ^ 2) * q11EdgeS002G019082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082P02LogY ^ 2) * q11EdgeS002G019082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082P02LogY ^ 2) * q11EdgeS002G019082P02LogH6)) = q11EdgeS002G019082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P02LogY ^ 2) 5 0 q11EdgeS002G019082P02LogH6 q11EdgeS002G019082P02LogH5 q11EdgeS002G019082P02LogH6_exact hBridge32
theorem q11EdgeS002G019082P02LogH4_exact : hsum (q11EdgeS002G019082P02LogY ^ 2) 4 2 = q11EdgeS002G019082P02LogH4 := by
  have hBridge1 : q11EdgeS002G019082P02LogY = N3.frac (-6730632183) (130708321289) := rfl
  have hInt2 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6730632183 : Int) * (-6730632183 : Int) * (17084665254188450621521 : Int) = (45301409582835345489 : Int) * 130708321289 * 130708321289 := rfl
  have hBridge6 : (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) = N3.frac (45301409582835345489) (17084665254188450621521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P02LogY ^ 2) = (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) := pow_two q11EdgeS002G019082P02LogY
  have hBridge8 : (q11EdgeS002G019082P02LogY ^ 2) = N3.frac (45301409582835345489) (17084665254188450621521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P02LogH4 = N3.frac (17121730043847134086012) (153761987287696055593689) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45301409582835345489 : Int) * (1 : Int) * (17084665254188450621521 : Int) = (4118309962075940499 : Int) * 17084665254188450621521 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G019082P02LogY ^ 2) * q11EdgeS002G019082P02LogH5) = N3.frac (4118309962075940499) (17084665254188450621521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (153761987287696055593689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17084665254188450621521 + (4118309962075940499 : Int) * 9) * (153761987287696055593689 : Int) = (17121730043847134086012 : Int) * 9 * 17084665254188450621521 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082P02LogY ^ 2) * q11EdgeS002G019082P02LogH5)) = N3.frac (17121730043847134086012) (153761987287696055593689) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153761987287696055593689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153761987287696055593689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17121730043847134086012 : Int) * 153761987287696055593689 = (17121730043847134086012 : Int) * 153761987287696055593689 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082P02LogY ^ 2) * q11EdgeS002G019082P02LogH5)) = q11EdgeS002G019082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P02LogY ^ 2) 4 1 q11EdgeS002G019082P02LogH5 q11EdgeS002G019082P02LogH4 q11EdgeS002G019082P02LogH5_exact hBridge32
theorem q11EdgeS002G019082P02LogH3_exact : hsum (q11EdgeS002G019082P02LogY ^ 2) 3 3 = q11EdgeS002G019082P02LogH3 := by
  have hBridge1 : q11EdgeS002G019082P02LogY = N3.frac (-6730632183) (130708321289) := rfl
  have hInt2 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6730632183 : Int) * (-6730632183 : Int) * (17084665254188450621521 : Int) = (45301409582835345489 : Int) * 130708321289 * 130708321289 := rfl
  have hBridge6 : (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) = N3.frac (45301409582835345489) (17084665254188450621521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P02LogY ^ 2) = (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) := pow_two q11EdgeS002G019082P02LogY
  have hBridge8 : (q11EdgeS002G019082P02LogY ^ 2) = N3.frac (45301409582835345489) (17084665254188450621521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P02LogH3 = N3.frac (41784151605832514914068323282971365817945715) (291885786847674116087224580299419651188353441) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P02LogH4 = N3.frac (17121730043847134086012) (153761987287696055593689) := rfl
  have hInt19 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153761987287696055593689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (291885786847674116087224580299419651188353441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45301409582835345489 : Int) * (17121730043847134086012 : Int) * (291885786847674116087224580299419651188353441 : Int) = (86182056164784044464811811625701362466652 : Int) * 17084665254188450621521 * 153761987287696055593689 := rfl
  have hBridge23 : ((q11EdgeS002G019082P02LogY ^ 2) * q11EdgeS002G019082P02LogH4) = N3.frac (86182056164784044464811811625701362466652) (291885786847674116087224580299419651188353441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (291885786847674116087224580299419651188353441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (291885786847674116087224580299419651188353441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 291885786847674116087224580299419651188353441 + (86182056164784044464811811625701362466652 : Int) * 7) * (291885786847674116087224580299419651188353441 : Int) = (41784151605832514914068323282971365817945715 : Int) * 7 * 291885786847674116087224580299419651188353441 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082P02LogY ^ 2) * q11EdgeS002G019082P02LogH4)) = N3.frac (41784151605832514914068323282971365817945715) (291885786847674116087224580299419651188353441) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (291885786847674116087224580299419651188353441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (291885786847674116087224580299419651188353441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41784151605832514914068323282971365817945715 : Int) * 291885786847674116087224580299419651188353441 = (41784151605832514914068323282971365817945715 : Int) * 291885786847674116087224580299419651188353441 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082P02LogY ^ 2) * q11EdgeS002G019082P02LogH4)) = q11EdgeS002G019082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P02LogY ^ 2) 3 2 q11EdgeS002G019082P02LogH4 q11EdgeS002G019082P02LogH3 q11EdgeS002G019082P02LogH4_exact hBridge32
theorem q11EdgeS002G019082P02LogH2_exact : hsum (q11EdgeS002G019082P02LogY ^ 2) 2 4 = q11EdgeS002G019082P02LogH2 := by
  have hBridge1 : q11EdgeS002G019082P02LogY = N3.frac (-6730632183) (130708321289) := rfl
  have hInt2 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6730632183 : Int) * (-6730632183 : Int) * (17084665254188450621521 : Int) = (45301409582835345489 : Int) * 130708321289 * 130708321289 := rfl
  have hBridge6 : (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) = N3.frac (45301409582835345489) (17084665254188450621521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P02LogY ^ 2) = (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) := pow_two q11EdgeS002G019082P02LogY
  have hBridge8 : (q11EdgeS002G019082P02LogY ^ 2) = N3.frac (45301409582835345489) (17084665254188450621521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P02LogH2 = N3.frac (4996235365577749749679013319588113932454740533876130400584429651936) (24933854803739571098875792674330648039138979242330426230965345018805) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P02LogH3 = N3.frac (41784151605832514914068323282971365817945715) (291885786847674116087224580299419651188353441) := rfl
  have hInt19 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (291885786847674116087224580299419651188353441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4986770960747914219775158534866129607827795848466085246193069003761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45301409582835345489 : Int) * (41784151605832514914068323282971365817945715 : Int) * (4986770960747914219775158534866129607827795848466085246193069003761 : Int) = (1892880965967105980770956944396864925388937082009030878272129635 : Int) * 17084665254188450621521 * 291885786847674116087224580299419651188353441 := rfl
  have hBridge23 : ((q11EdgeS002G019082P02LogY ^ 2) * q11EdgeS002G019082P02LogH3) = N3.frac (1892880965967105980770956944396864925388937082009030878272129635) (4986770960747914219775158534866129607827795848466085246193069003761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4986770960747914219775158534866129607827795848466085246193069003761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24933854803739571098875792674330648039138979242330426230965345018805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4986770960747914219775158534866129607827795848466085246193069003761 + (1892880965967105980770956944396864925388937082009030878272129635 : Int) * 5) * (24933854803739571098875792674330648039138979242330426230965345018805 : Int) = (4996235365577749749679013319588113932454740533876130400584429651936 : Int) * 5 * 4986770960747914219775158534866129607827795848466085246193069003761 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082P02LogY ^ 2) * q11EdgeS002G019082P02LogH3)) = N3.frac (4996235365577749749679013319588113932454740533876130400584429651936) (24933854803739571098875792674330648039138979242330426230965345018805) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24933854803739571098875792674330648039138979242330426230965345018805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24933854803739571098875792674330648039138979242330426230965345018805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4996235365577749749679013319588113932454740533876130400584429651936 : Int) * 24933854803739571098875792674330648039138979242330426230965345018805 = (4996235365577749749679013319588113932454740533876130400584429651936 : Int) * 24933854803739571098875792674330648039138979242330426230965345018805 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082P02LogY ^ 2) * q11EdgeS002G019082P02LogH3)) = q11EdgeS002G019082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P02LogY ^ 2) 2 3 q11EdgeS002G019082P02LogH3 q11EdgeS002G019082P02LogH2 q11EdgeS002G019082P02LogH3_exact hBridge32
theorem q11EdgeS002G019082P02LogH1_exact : hsum (q11EdgeS002G019082P02LogY ^ 2) 1 5 = q11EdgeS002G019082P02LogH1 := by
  have hBridge1 : q11EdgeS002G019082P02LogY = N3.frac (-6730632183) (130708321289) := rfl
  have hInt2 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6730632183 : Int) * (-6730632183 : Int) * (17084665254188450621521 : Int) = (45301409582835345489 : Int) * 130708321289 * 130708321289 := rfl
  have hBridge6 : (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) = N3.frac (45301409582835345489) (17084665254188450621521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P02LogY ^ 2) = (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) := pow_two q11EdgeS002G019082P02LogY
  have hBridge8 : (q11EdgeS002G019082P02LogY ^ 2) = N3.frac (45301409582835345489) (17084665254188450621521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P02LogH1 = N3.frac (426665572332434094236957120997107051902742605293846781729693762987721388070648407415852517) (1277959688455287720157514841640349017006320300312312958761295486249722062598228011048107215) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P02LogH2 = N3.frac (4996235365577749749679013319588113932454740533876130400584429651936) (24933854803739571098875792674330648039138979242330426230965345018805) := rfl
  have hInt19 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24933854803739571098875792674330648039138979242330426230965345018805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (425986562818429240052504947213449672335440100104104319587098495416574020866076003682702405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45301409582835345489 : Int) * (4996235365577749749679013319588113932454740533876130400584429651936 : Int) * (425986562818429240052504947213449672335440100104104319587098495416574020866076003682702405 : Int) = (226336504668284728150724594552459855767501729914154047531755857049122401524134577716704 : Int) * 17084665254188450621521 * 24933854803739571098875792674330648039138979242330426230965345018805 := rfl
  have hBridge23 : ((q11EdgeS002G019082P02LogY ^ 2) * q11EdgeS002G019082P02LogH2) = N3.frac (226336504668284728150724594552459855767501729914154047531755857049122401524134577716704) (425986562818429240052504947213449672335440100104104319587098495416574020866076003682702405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (425986562818429240052504947213449672335440100104104319587098495416574020866076003682702405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1277959688455287720157514841640349017006320300312312958761295486249722062598228011048107215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 425986562818429240052504947213449672335440100104104319587098495416574020866076003682702405 + (226336504668284728150724594552459855767501729914154047531755857049122401524134577716704 : Int) * 3) * (1277959688455287720157514841640349017006320300312312958761295486249722062598228011048107215 : Int) = (426665572332434094236957120997107051902742605293846781729693762987721388070648407415852517 : Int) * 3 * 425986562818429240052504947213449672335440100104104319587098495416574020866076003682702405 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082P02LogY ^ 2) * q11EdgeS002G019082P02LogH2)) = N3.frac (426665572332434094236957120997107051902742605293846781729693762987721388070648407415852517) (1277959688455287720157514841640349017006320300312312958761295486249722062598228011048107215) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1277959688455287720157514841640349017006320300312312958761295486249722062598228011048107215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1277959688455287720157514841640349017006320300312312958761295486249722062598228011048107215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (426665572332434094236957120997107051902742605293846781729693762987721388070648407415852517 : Int) * 1277959688455287720157514841640349017006320300312312958761295486249722062598228011048107215 = (426665572332434094236957120997107051902742605293846781729693762987721388070648407415852517 : Int) * 1277959688455287720157514841640349017006320300312312958761295486249722062598228011048107215 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082P02LogY ^ 2) * q11EdgeS002G019082P02LogH2)) = q11EdgeS002G019082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P02LogY ^ 2) 1 4 q11EdgeS002G019082P02LogH2 q11EdgeS002G019082P02LogH1 q11EdgeS002G019082P02LogH2_exact hBridge32
theorem q11EdgeS002G019082P02LogH0_exact : hsum (q11EdgeS002G019082P02LogY ^ 2) 0 6 = q11EdgeS002G019082P02LogH0 := by
  have hBridge1 : q11EdgeS002G019082P02LogY = N3.frac (-6730632183) (130708321289) := rfl
  have hInt2 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6730632183 : Int) * (-6730632183 : Int) * (17084665254188450621521 : Int) = (45301409582835345489 : Int) * 130708321289 * 130708321289 := rfl
  have hBridge6 : (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) = N3.frac (45301409582835345489) (17084665254188450621521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P02LogY ^ 2) = (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) := pow_two q11EdgeS002G019082P02LogY
  have hBridge8 : (q11EdgeS002G019082P02LogY ^ 2) = N3.frac (45301409582835345489) (17084665254188450621521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P02LogH0 = N3.frac (7284280679150892599947786934524472709676766410765405457909214785147467510877401444971280923668419184579519873276) (7277837828535183780905383907081582002402280398848940338100698207148429955564017031477755865124165023099131458005) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P02LogH1 = N3.frac (426665572332434094236957120997107051902742605293846781729693762987721388070648407415852517) (1277959688455287720157514841640349017006320300312312958761295486249722062598228011048107215) := rfl
  have hInt19 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1277959688455287720157514841640349017006320300312312958761295486249722062598228011048107215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7277837828535183780905383907081582002402280398848940338100698207148429955564017031477755865124165023099131458005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45301409582835345489 : Int) * (426665572332434094236957120997107051902742605293846781729693762987721388070648407415852517 : Int) * (7277837828535183780905383907081582002402280398848940338100698207148429955564017031477755865124165023099131458005 : Int) = (6442850615708819042403027442890707274486011916465119808516577999037555313384413493525058544254161480388415271 : Int) * 17084665254188450621521 * 1277959688455287720157514841640349017006320300312312958761295486249722062598228011048107215 := rfl
  have hBridge23 : ((q11EdgeS002G019082P02LogY ^ 2) * q11EdgeS002G019082P02LogH1) = N3.frac (6442850615708819042403027442890707274486011916465119808516577999037555313384413493525058544254161480388415271) (7277837828535183780905383907081582002402280398848940338100698207148429955564017031477755865124165023099131458005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7277837828535183780905383907081582002402280398848940338100698207148429955564017031477755865124165023099131458005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7277837828535183780905383907081582002402280398848940338100698207148429955564017031477755865124165023099131458005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7277837828535183780905383907081582002402280398848940338100698207148429955564017031477755865124165023099131458005 + (6442850615708819042403027442890707274486011916465119808516577999037555313384413493525058544254161480388415271 : Int) * 1) * (7277837828535183780905383907081582002402280398848940338100698207148429955564017031477755865124165023099131458005 : Int) = (7284280679150892599947786934524472709676766410765405457909214785147467510877401444971280923668419184579519873276 : Int) * 1 * 7277837828535183780905383907081582002402280398848940338100698207148429955564017031477755865124165023099131458005 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082P02LogY ^ 2) * q11EdgeS002G019082P02LogH1)) = N3.frac (7284280679150892599947786934524472709676766410765405457909214785147467510877401444971280923668419184579519873276) (7277837828535183780905383907081582002402280398848940338100698207148429955564017031477755865124165023099131458005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7277837828535183780905383907081582002402280398848940338100698207148429955564017031477755865124165023099131458005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7277837828535183780905383907081582002402280398848940338100698207148429955564017031477755865124165023099131458005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7284280679150892599947786934524472709676766410765405457909214785147467510877401444971280923668419184579519873276 : Int) * 7277837828535183780905383907081582002402280398848940338100698207148429955564017031477755865124165023099131458005 = (7284280679150892599947786934524472709676766410765405457909214785147467510877401444971280923668419184579519873276 : Int) * 7277837828535183780905383907081582002402280398848940338100698207148429955564017031477755865124165023099131458005 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082P02LogY ^ 2) * q11EdgeS002G019082P02LogH1)) = q11EdgeS002G019082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P02LogY ^ 2) 0 5 q11EdgeS002G019082P02LogH1 q11EdgeS002G019082P02LogH0 q11EdgeS002G019082P02LogH1_exact hBridge32
theorem q11EdgeS002G019082P02LogP0_exact : (q11EdgeS002G019082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G019082P02LogP0 := by
  have hBridge1 : q11EdgeS002G019082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G019082P02LogP1_exact : (q11EdgeS002G019082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G019082P02LogP1 := by
  have hBridge1 : q11EdgeS002G019082P02LogP1 = N3.frac (45301409582835345489) (17084665254188450621521) := rfl
  have hBridge2 : q11EdgeS002G019082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082P02LogY = N3.frac (-6730632183) (130708321289) := rfl
  have hInt4 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6730632183 : Int) * (-6730632183 : Int) * (17084665254188450621521 : Int) = (45301409582835345489 : Int) * 130708321289 * 130708321289 := rfl
  have hBridge8 : (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) = N3.frac (45301409582835345489) (17084665254188450621521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P02LogY ^ 2) = (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) := pow_two q11EdgeS002G019082P02LogY
  have hBridge10 : (q11EdgeS002G019082P02LogY ^ 2) = N3.frac (45301409582835345489) (17084665254188450621521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (45301409582835345489 : Int) * (17084665254188450621521 : Int) = (45301409582835345489 : Int) * 1 * 17084665254188450621521 := rfl
  have hBridge15 : (q11EdgeS002G019082P02LogP0 * (q11EdgeS002G019082P02LogY ^ 2)) = N3.frac (45301409582835345489) (17084665254188450621521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45301409582835345489 : Int) * 17084665254188450621521 = (45301409582835345489 : Int) * 17084665254188450621521 := rfl
  have hBridge19 : (q11EdgeS002G019082P02LogP0 * (q11EdgeS002G019082P02LogY ^ 2)) = q11EdgeS002G019082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P02LogY ^ 2) 0 q11EdgeS002G019082P02LogP0 q11EdgeS002G019082P02LogP1 q11EdgeS002G019082P02LogP0_exact hBridge19
theorem q11EdgeS002G019082P02LogP2_exact : (q11EdgeS002G019082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G019082P02LogP2 := by
  have hBridge1 : q11EdgeS002G019082P02LogP2 = N3.frac (2052217710191806071004027953281992649121) (291885786847674116087224580299419651188353441) := rfl
  have hBridge2 : q11EdgeS002G019082P02LogP1 = N3.frac (45301409582835345489) (17084665254188450621521) := rfl
  have hBridge3 : q11EdgeS002G019082P02LogY = N3.frac (-6730632183) (130708321289) := rfl
  have hInt4 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6730632183 : Int) * (-6730632183 : Int) * (17084665254188450621521 : Int) = (45301409582835345489 : Int) * 130708321289 * 130708321289 := rfl
  have hBridge8 : (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) = N3.frac (45301409582835345489) (17084665254188450621521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P02LogY ^ 2) = (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) := pow_two q11EdgeS002G019082P02LogY
  have hBridge10 : (q11EdgeS002G019082P02LogY ^ 2) = N3.frac (45301409582835345489) (17084665254188450621521) := hBridge9.trans hBridge8
  have hInt11 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (291885786847674116087224580299419651188353441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45301409582835345489 : Int) * (45301409582835345489 : Int) * (291885786847674116087224580299419651188353441 : Int) = (2052217710191806071004027953281992649121 : Int) * 17084665254188450621521 * 17084665254188450621521 := rfl
  have hBridge15 : (q11EdgeS002G019082P02LogP1 * (q11EdgeS002G019082P02LogY ^ 2)) = N3.frac (2052217710191806071004027953281992649121) (291885786847674116087224580299419651188353441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (291885786847674116087224580299419651188353441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (291885786847674116087224580299419651188353441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2052217710191806071004027953281992649121 : Int) * 291885786847674116087224580299419651188353441 = (2052217710191806071004027953281992649121 : Int) * 291885786847674116087224580299419651188353441 := rfl
  have hBridge19 : (q11EdgeS002G019082P02LogP1 * (q11EdgeS002G019082P02LogY ^ 2)) = q11EdgeS002G019082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P02LogY ^ 2) 1 q11EdgeS002G019082P02LogP1 q11EdgeS002G019082P02LogP2 q11EdgeS002G019082P02LogP1_exact hBridge19
theorem q11EdgeS002G019082P02LogP3_exact : (q11EdgeS002G019082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G019082P02LogP3 := by
  have hBridge1 : q11EdgeS002G019082P02LogP3 = N3.frac (92968355042547493409522278809580738594547648581796387165169) (4986770960747914219775158534866129607827795848466085246193069003761) := rfl
  have hBridge2 : q11EdgeS002G019082P02LogP2 = N3.frac (2052217710191806071004027953281992649121) (291885786847674116087224580299419651188353441) := rfl
  have hBridge3 : q11EdgeS002G019082P02LogY = N3.frac (-6730632183) (130708321289) := rfl
  have hInt4 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6730632183 : Int) * (-6730632183 : Int) * (17084665254188450621521 : Int) = (45301409582835345489 : Int) * 130708321289 * 130708321289 := rfl
  have hBridge8 : (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) = N3.frac (45301409582835345489) (17084665254188450621521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P02LogY ^ 2) = (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) := pow_two q11EdgeS002G019082P02LogY
  have hBridge10 : (q11EdgeS002G019082P02LogY ^ 2) = N3.frac (45301409582835345489) (17084665254188450621521) := hBridge9.trans hBridge8
  have hInt11 : (291885786847674116087224580299419651188353441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4986770960747914219775158534866129607827795848466085246193069003761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2052217710191806071004027953281992649121 : Int) * (45301409582835345489 : Int) * (4986770960747914219775158534866129607827795848466085246193069003761 : Int) = (92968355042547493409522278809580738594547648581796387165169 : Int) * 291885786847674116087224580299419651188353441 * 17084665254188450621521 := rfl
  have hBridge15 : (q11EdgeS002G019082P02LogP2 * (q11EdgeS002G019082P02LogY ^ 2)) = N3.frac (92968355042547493409522278809580738594547648581796387165169) (4986770960747914219775158534866129607827795848466085246193069003761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4986770960747914219775158534866129607827795848466085246193069003761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4986770960747914219775158534866129607827795848466085246193069003761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92968355042547493409522278809580738594547648581796387165169 : Int) * 4986770960747914219775158534866129607827795848466085246193069003761 = (92968355042547493409522278809580738594547648581796387165169 : Int) * 4986770960747914219775158534866129607827795848466085246193069003761 := rfl
  have hBridge19 : (q11EdgeS002G019082P02LogP2 * (q11EdgeS002G019082P02LogY ^ 2)) = q11EdgeS002G019082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P02LogY ^ 2) 2 q11EdgeS002G019082P02LogP2 q11EdgeS002G019082P02LogP3 q11EdgeS002G019082P02LogP2_exact hBridge19
theorem q11EdgeS002G019082P02LogP4_exact : (q11EdgeS002G019082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G019082P02LogP4 := by
  have hBridge1 : q11EdgeS002G019082P02LogP4 = N3.frac (4211597530024899731636756862994718090018261620385203142535529612784279422072641) (85197312563685848010500989442689934467088020020820863917419699083314804173215200736540481) := rfl
  have hBridge2 : q11EdgeS002G019082P02LogP3 = N3.frac (92968355042547493409522278809580738594547648581796387165169) (4986770960747914219775158534866129607827795848466085246193069003761) := rfl
  have hBridge3 : q11EdgeS002G019082P02LogY = N3.frac (-6730632183) (130708321289) := rfl
  have hInt4 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6730632183 : Int) * (-6730632183 : Int) * (17084665254188450621521 : Int) = (45301409582835345489 : Int) * 130708321289 * 130708321289 := rfl
  have hBridge8 : (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) = N3.frac (45301409582835345489) (17084665254188450621521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P02LogY ^ 2) = (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) := pow_two q11EdgeS002G019082P02LogY
  have hBridge10 : (q11EdgeS002G019082P02LogY ^ 2) = N3.frac (45301409582835345489) (17084665254188450621521) := hBridge9.trans hBridge8
  have hInt11 : (4986770960747914219775158534866129607827795848466085246193069003761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85197312563685848010500989442689934467088020020820863917419699083314804173215200736540481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92968355042547493409522278809580738594547648581796387165169 : Int) * (45301409582835345489 : Int) * (85197312563685848010500989442689934467088020020820863917419699083314804173215200736540481 : Int) = (4211597530024899731636756862994718090018261620385203142535529612784279422072641 : Int) * 4986770960747914219775158534866129607827795848466085246193069003761 * 17084665254188450621521 := rfl
  have hBridge15 : (q11EdgeS002G019082P02LogP3 * (q11EdgeS002G019082P02LogY ^ 2)) = N3.frac (4211597530024899731636756862994718090018261620385203142535529612784279422072641) (85197312563685848010500989442689934467088020020820863917419699083314804173215200736540481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85197312563685848010500989442689934467088020020820863917419699083314804173215200736540481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85197312563685848010500989442689934467088020020820863917419699083314804173215200736540481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4211597530024899731636756862994718090018261620385203142535529612784279422072641 : Int) * 85197312563685848010500989442689934467088020020820863917419699083314804173215200736540481 = (4211597530024899731636756862994718090018261620385203142535529612784279422072641 : Int) * 85197312563685848010500989442689934467088020020820863917419699083314804173215200736540481 := rfl
  have hBridge19 : (q11EdgeS002G019082P02LogP3 * (q11EdgeS002G019082P02LogY ^ 2)) = q11EdgeS002G019082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P02LogY ^ 2) 3 q11EdgeS002G019082P02LogP3 q11EdgeS002G019082P02LogP4 q11EdgeS002G019082P02LogP3_exact hBridge19
theorem q11EdgeS002G019082P02LogP5_exact : (q11EdgeS002G019082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G019082P02LogP5 := by
  have hBridge1 : q11EdgeS002G019082P02LogP5 = N3.frac (190791304705715664399548447945173258730634444312024538944486162863496184194312225842789969689666449) (1455567565707036756181076781416316400480456079769788067620139641429685991112803406295551173024833004619826291601) := rfl
  have hBridge2 : q11EdgeS002G019082P02LogP4 = N3.frac (4211597530024899731636756862994718090018261620385203142535529612784279422072641) (85197312563685848010500989442689934467088020020820863917419699083314804173215200736540481) := rfl
  have hBridge3 : q11EdgeS002G019082P02LogY = N3.frac (-6730632183) (130708321289) := rfl
  have hInt4 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6730632183 : Int) * (-6730632183 : Int) * (17084665254188450621521 : Int) = (45301409582835345489 : Int) * 130708321289 * 130708321289 := rfl
  have hBridge8 : (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) = N3.frac (45301409582835345489) (17084665254188450621521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P02LogY ^ 2) = (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) := pow_two q11EdgeS002G019082P02LogY
  have hBridge10 : (q11EdgeS002G019082P02LogY ^ 2) = N3.frac (45301409582835345489) (17084665254188450621521) := hBridge9.trans hBridge8
  have hInt11 : (85197312563685848010500989442689934467088020020820863917419699083314804173215200736540481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1455567565707036756181076781416316400480456079769788067620139641429685991112803406295551173024833004619826291601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4211597530024899731636756862994718090018261620385203142535529612784279422072641 : Int) * (45301409582835345489 : Int) * (1455567565707036756181076781416316400480456079769788067620139641429685991112803406295551173024833004619826291601 : Int) = (190791304705715664399548447945173258730634444312024538944486162863496184194312225842789969689666449 : Int) * 85197312563685848010500989442689934467088020020820863917419699083314804173215200736540481 * 17084665254188450621521 := rfl
  have hBridge15 : (q11EdgeS002G019082P02LogP4 * (q11EdgeS002G019082P02LogY ^ 2)) = N3.frac (190791304705715664399548447945173258730634444312024538944486162863496184194312225842789969689666449) (1455567565707036756181076781416316400480456079769788067620139641429685991112803406295551173024833004619826291601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1455567565707036756181076781416316400480456079769788067620139641429685991112803406295551173024833004619826291601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1455567565707036756181076781416316400480456079769788067620139641429685991112803406295551173024833004619826291601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (190791304705715664399548447945173258730634444312024538944486162863496184194312225842789969689666449 : Int) * 1455567565707036756181076781416316400480456079769788067620139641429685991112803406295551173024833004619826291601 = (190791304705715664399548447945173258730634444312024538944486162863496184194312225842789969689666449 : Int) * 1455567565707036756181076781416316400480456079769788067620139641429685991112803406295551173024833004619826291601 := rfl
  have hBridge19 : (q11EdgeS002G019082P02LogP4 * (q11EdgeS002G019082P02LogY ^ 2)) = q11EdgeS002G019082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P02LogY ^ 2) 4 q11EdgeS002G019082P02LogP4 q11EdgeS002G019082P02LogP5 q11EdgeS002G019082P02LogP4_exact hBridge19
theorem q11EdgeS002G019082P02LogP6_exact : (q11EdgeS002G019082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G019082P02LogP6 := by
  have hBridge1 : q11EdgeS002G019082P02LogP6 = N3.frac (8643115039317165945123544388989500763338080173500059195522949031475379934251593677929745375828269063467223916086798561) (24867884614958675424051012302275009373835723980436878009059761918503240027259699556115522664893389015954558112919116860625265032145121) := rfl
  have hBridge2 : q11EdgeS002G019082P02LogP5 = N3.frac (190791304705715664399548447945173258730634444312024538944486162863496184194312225842789969689666449) (1455567565707036756181076781416316400480456079769788067620139641429685991112803406295551173024833004619826291601) := rfl
  have hBridge3 : q11EdgeS002G019082P02LogY = N3.frac (-6730632183) (130708321289) := rfl
  have hInt4 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6730632183 : Int) * (-6730632183 : Int) * (17084665254188450621521 : Int) = (45301409582835345489 : Int) * 130708321289 * 130708321289 := rfl
  have hBridge8 : (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) = N3.frac (45301409582835345489) (17084665254188450621521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P02LogY ^ 2) = (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) := pow_two q11EdgeS002G019082P02LogY
  have hBridge10 : (q11EdgeS002G019082P02LogY ^ 2) = N3.frac (45301409582835345489) (17084665254188450621521) := hBridge9.trans hBridge8
  have hInt11 : (1455567565707036756181076781416316400480456079769788067620139641429685991112803406295551173024833004619826291601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24867884614958675424051012302275009373835723980436878009059761918503240027259699556115522664893389015954558112919116860625265032145121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (190791304705715664399548447945173258730634444312024538944486162863496184194312225842789969689666449 : Int) * (45301409582835345489 : Int) * (24867884614958675424051012302275009373835723980436878009059761918503240027259699556115522664893389015954558112919116860625265032145121 : Int) = (8643115039317165945123544388989500763338080173500059195522949031475379934251593677929745375828269063467223916086798561 : Int) * 1455567565707036756181076781416316400480456079769788067620139641429685991112803406295551173024833004619826291601 * 17084665254188450621521 := rfl
  have hBridge15 : (q11EdgeS002G019082P02LogP5 * (q11EdgeS002G019082P02LogY ^ 2)) = N3.frac (8643115039317165945123544388989500763338080173500059195522949031475379934251593677929745375828269063467223916086798561) (24867884614958675424051012302275009373835723980436878009059761918503240027259699556115522664893389015954558112919116860625265032145121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24867884614958675424051012302275009373835723980436878009059761918503240027259699556115522664893389015954558112919116860625265032145121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24867884614958675424051012302275009373835723980436878009059761918503240027259699556115522664893389015954558112919116860625265032145121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8643115039317165945123544388989500763338080173500059195522949031475379934251593677929745375828269063467223916086798561 : Int) * 24867884614958675424051012302275009373835723980436878009059761918503240027259699556115522664893389015954558112919116860625265032145121 = (8643115039317165945123544388989500763338080173500059195522949031475379934251593677929745375828269063467223916086798561 : Int) * 24867884614958675424051012302275009373835723980436878009059761918503240027259699556115522664893389015954558112919116860625265032145121 := rfl
  have hBridge19 : (q11EdgeS002G019082P02LogP5 * (q11EdgeS002G019082P02LogY ^ 2)) = q11EdgeS002G019082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P02LogY ^ 2) 5 q11EdgeS002G019082P02LogP5 q11EdgeS002G019082P02LogP6 q11EdgeS002G019082P02LogP5_exact hBridge19
def q11EdgeS002G019082P02LogPositive : QI := ⟨((1410911067099 : Rat) / 1099511627776), ((1410911067101 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082P02LogPositive_exact : logPos q11EdgeS002G019082P02LogArgument q11EdgeS002G019082P02LogK = q11EdgeS002G019082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G019082P02LogArgument q11EdgeS002G019082P02LogK q11EdgeS002G019082P02LogDown q11EdgeS002G019082P02LogUp q11EdgeS002G019082P02LogY q11EdgeS002G019082P02LogH0 q11EdgeS002G019082P02LogP6 q11EdgeS002G019082P02LogPositive
    q11EdgeS002G019082P02LogDown_exact q11EdgeS002G019082P02LogUp_exact q11EdgeS002G019082P02LogY_exact q11EdgeS002G019082P02LogH0_exact q11EdgeS002G019082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P02LogDown = N3.frac (61988844553) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G019082P02LogUp = N3.frac (991821512849) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G019082P02LogY = N3.frac (-6730632183) (130708321289) := rfl
  have hBridge7 : q11EdgeS002G019082P02LogH0 = N3.frac (7284280679150892599947786934524472709676766410765405457909214785147467510877401444971280923668419184579519873276) (7277837828535183780905383907081582002402280398848940338100698207148429955564017031477755865124165023099131458005) := rfl
  have hBridge8 : q11EdgeS002G019082P02LogP6 = N3.frac (8643115039317165945123544388989500763338080173500059195522949031475379934251593677929745375828269063467223916086798561) (24867884614958675424051012302275009373835723980436878009059761918503240027259699556115522664893389015954558112919116860625265032145121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (61988844553 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61988844552 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G019082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (130708321289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130708321288 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6730632183 : Int) * 1 < (0 : Int) * 130708321289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6730632182 rfl
  have hBridge16 : q11EdgeS002G019082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G019082P02LogY) = N3.frac (6730632183) (130708321289) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6730632183) (130708321289))
  have hInt18 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7277837828535183780905383907081582002402280398848940338100698207148429955564017031477755865124165023099131458005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (951273965181414893875242703036709542704397236199014359489658349295183259143773531357862540075353511717097381109764550968445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6730632183 : Int) * (7284280679150892599947786934524472709676766410765405457909214785147467510877401444971280923668419184579519873276 : Int) * (951273965181414893875242703036709542704397236199014359489658349295183259143773531357862540075353511717097381109764550968445 : Int) = (-49027813969098094846385118861137329820855659531671035638047612925172975229658340732934406895576628584465533781759527241508 : Int) * 130708321289 * 7277837828535183780905383907081582002402280398848940338100698207148429955564017031477755865124165023099131458005 := rfl
  have hBridge22 : (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogH0) = N3.frac (-49027813969098094846385118861137329820855659531671035638047612925172975229658340732934406895576628584465533781759527241508) (951273965181414893875242703036709542704397236199014359489658349295183259143773531357862540075353511717097381109764550968445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (951273965181414893875242703036709542704397236199014359489658349295183259143773531357862540075353511717097381109764550968445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (951273965181414893875242703036709542704397236199014359489658349295183259143773531357862540075353511717097381109764550968445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-49027813969098094846385118861137329820855659531671035638047612925172975229658340732934406895576628584465533781759527241508 : Int) * (951273965181414893875242703036709542704397236199014359489658349295183259143773531357862540075353511717097381109764550968445 : Int) = (-98055627938196189692770237722274659641711319063342071276095225850345950459316681465868813791153257168931067563519054483016 : Int) * 1 * 951273965181414893875242703036709542704397236199014359489658349295183259143773531357862540075353511717097381109764550968445 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogH0)) = N3.frac (-98055627938196189692770237722274659641711319063342071276095225850345950459316681465868813791153257168931067563519054483016) (951273965181414893875242703036709542704397236199014359489658349295183259143773531357862540075353511717097381109764550968445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (24867884614958675424051012302275009373835723980436878009059761918503240027259699556115522664893389015954558112919116860625265032145121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3250439452029798602784728033931453510870806520340865401392282013645568531470545927822358421283046572429451928847453468288744175252401388541780969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6730632183 : Int) * (8643115039317165945123544388989500763338080173500059195522949031475379934251593677929745375828269063467223916086798561 : Int) * (3250439452029798602784728033931453510870806520340865401392282013645568531470545927822358421283046572429451928847453468288744175252401388541780969 : Int) = (58173628244999427454600139775561804686826348925193722173791850266316872157626200427713281039545178039755766855281097816104688663 : Int) * 130708321289 * 24867884614958675424051012302275009373835723980436878009059761918503240027259699556115522664893389015954558112919116860625265032145121 := rfl
  have hBridge32 : ((-q11EdgeS002G019082P02LogY) * q11EdgeS002G019082P02LogP6) = N3.frac (58173628244999427454600139775561804686826348925193722173791850266316872157626200427713281039545178039755766855281097816104688663) (3250439452029798602784728033931453510870806520340865401392282013645568531470545927822358421283046572429451928847453468288744175252401388541780969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (130708321289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6730632183 : Int) * (-6730632183 : Int) * (17084665254188450621521 : Int) = (45301409582835345489 : Int) * 130708321289 * 130708321289 := rfl
  have hBridge37 : (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) = N3.frac (45301409582835345489) (17084665254188450621521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G019082P02LogY ^ 2) = (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogY) := pow_two q11EdgeS002G019082P02LogY
  have hBridge39 : (q11EdgeS002G019082P02LogY ^ 2) = N3.frac (45301409582835345489) (17084665254188450621521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 17084665254188450621521 - (45301409582835345489 : Int) * 1) * (17084665254188450621521 : Int) = (17039363844605615276032 : Int) * 1 * 17084665254188450621521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G019082P02LogY ^ 2)) = N3.frac (17039363844605615276032) (17084665254188450621521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3250439452029798602784728033931453510870806520340865401392282013645568531470545927822358421283046572429451928847453468288744175252401388541780969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17084665254188450621521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3241820641725364377693261059751821736491530180127389057901149350540345925813254598015548997129873398610397470277468232375846255785572670319362048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (17039363844605615276032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (58173628244999427454600139775561804686826348925193722173791850266316872157626200427713281039545178039755766855281097816104688663 : Int) * 17084665254188450621521 * (3241820641725364377693261059751821736491530180127389057901149350540345925813254598015548997129873398610397470277468232375846255785572670319362048 : Int) = (58173628244999427454600139775561804686826348925193722173791850266316872157626200427713281039545178039755766855281097816104688663 : Int) * 3250439452029798602784728033931453510870806520340865401392282013645568531470545927822358421283046572429451928847453468288744175252401388541780969 * (17039363844605615276032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G019082P02LogY) * q11EdgeS002G019082P02LogP6) / ((1 : Rat) - (q11EdgeS002G019082P02LogY ^ 2))) = N3.frac (58173628244999427454600139775561804686826348925193722173791850266316872157626200427713281039545178039755766855281097816104688663) (3241820641725364377693261059751821736491530180127389057901149350540345925813254598015548997129873398610397470277468232375846255785572670319362048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3241820641725364377693261059751821736491530180127389057901149350540345925813254598015548997129873398610397470277468232375846255785572670319362048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1620910320862682188846630529875910868245765090063694528950574675270172962906627299007774498564936699305198735138734116187923127892786335159681024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (58173628244999427454600139775561804686826348925193722173791850266316872157626200427713281039545178039755766855281097816104688663 : Int) * (1620910320862682188846630529875910868245765090063694528950574675270172962906627299007774498564936699305198735138734116187923127892786335159681024 : Int) = (58173628244999427454600139775561804686826348925193722173791850266316872157626200427713281039545178039755766855281097816104688663 : Int) * 1 * 3241820641725364377693261059751821736491530180127389057901149350540345925813254598015548997129873398610397470277468232375846255785572670319362048 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G019082P02LogY) * q11EdgeS002G019082P02LogP6) / ((1 : Rat) - (q11EdgeS002G019082P02LogY ^ 2)))) = N3.frac (58173628244999427454600139775561804686826348925193722173791850266316872157626200427713281039545178039755766855281097816104688663) (1620910320862682188846630529875910868245765090063694528950574675270172962906627299007774498564936699305198735138734116187923127892786335159681024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G019082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G019082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G019082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G019082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((991821512849 : Int) * 68719476736 - (61988844553 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS002G019082P02LogUp - q11EdgeS002G019082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (991821512848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (61988844553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (991821512848 : Int) = (1 : Int) * 1099511627776 * (61988844553 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G019082P02LogUp - q11EdgeS002G019082P02LogDown) / q11EdgeS002G019082P02LogDown) = N3.frac (1) (991821512848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (951273965181414893875242703036709542704397236199014359489658349295183259143773531357862540075353511717097381109764550968445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1620910320862682188846630529875910868245765090063694528950574675270172962906627299007774498564936699305198735138734116187923127892786335159681024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8104551604313410944233152649379554341228825450318472644752873376350864814533136495038872492824683496525993675693670580939615639463931675798405120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-98055627938196189692770237722274659641711319063342071276095225850345950459316681465868813791153257168931067563519054483016 : Int) * 1620910320862682188846630529875910868245765090063694528950574675270172962906627299007774498564936699305198735138734116187923127892786335159681024 - (58173628244999427454600139775561804686826348925193722173791850266316872157626200427713281039545178039755766855281097816104688663 : Int) * 951273965181414893875242703036709542704397236199014359489658349295183259143773531357862540075353511717097381109764550968445) * (8104551604313410944233152649379554341228825450318472644752873376350864814533136495038872492824683496525993675693670580939615639463931675798405120 : Int) = (-835402760725100494573059441647721987865354613452669777042430958490465854876636581497212015627102007225378958230953109628749264579252771471379571 : Int) * 951273965181414893875242703036709542704397236199014359489658349295183259143773531357862540075353511717097381109764550968445 * 1620910320862682188846630529875910868245765090063694528950574675270172962906627299007774498564936699305198735138734116187923127892786335159681024 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P02LogY) * q11EdgeS002G019082P02LogP6) / ((1 : Rat) - (q11EdgeS002G019082P02LogY ^ 2))))) = N3.frac (-835402760725100494573059441647721987865354613452669777042430958490465854876636581497212015627102007225378958230953109628749264579252771471379571) (8104551604313410944233152649379554341228825450318472644752873376350864814533136495038872492824683496525993675693670580939615639463931675798405120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G019082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8104551604313410944233152649379554341228825450318472644752873376350864814533136495038872492824683496525993675693670580939615639463931675798405120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (772910271102276892112078919351535257456667466194007172084128701815687638715089463714492081911533689167594306535117204755746425577538650112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-835402760725100494573059441647721987865354613452669777042430958490465854876636581497212015627102007225378958230953109628749264579252771471379571 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 8104551604313410944233152649379554341228825450318472644752873376350864814533136495038872492824683496525993675693670580939615639463931675798405120) * (772910271102276892112078919351535257456667466194007172084128701815687638715089463714492081911533689167594306535117204755746425577538650112000000000000000000000 : Int) = (991810934804891975527407444689638641241658908376137694144142537064828055102759318594354225937172878233789510094979615313064427192954595353952886608476044737533 : Int) * 8104551604313410944233152649379554341228825450318472644752873376350864814533136495038872492824683496525993675693670580939615639463931675798405120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P02LogY) * q11EdgeS002G019082P02LogP6) / ((1 : Rat) - (q11EdgeS002G019082P02LogY ^ 2))))) + ((q11EdgeS002G019082P02LogK : Rat) * L2.lo)) = N3.frac (991810934804891975527407444689638641241658908376137694144142537064828055102759318594354225937172878233789510094979615313064427192954595353952886608476044737533) (772910271102276892112078919351535257456667466194007172084128701815687638715089463714492081911533689167594306535117204755746425577538650112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (951273965181414893875242703036709542704397236199014359489658349295183259143773531357862540075353511717097381109764550968445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1620910320862682188846630529875910868245765090063694528950574675270172962906627299007774498564936699305198735138734116187923127892786335159681024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8104551604313410944233152649379554341228825450318472644752873376350864814533136495038872492824683496525993675693670580939615639463931675798405120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-98055627938196189692770237722274659641711319063342071276095225850345950459316681465868813791153257168931067563519054483016 : Int) * 1620910320862682188846630529875910868245765090063694528950574675270172962906627299007774498564936699305198735138734116187923127892786335159681024 + (58173628244999427454600139775561804686826348925193722173791850266316872157626200427713281039545178039755766855281097816104688663 : Int) * 951273965181414893875242703036709542704397236199014359489658349295183259143773531357862540075353511717097381109764550968445) * (8104551604313410944233152649379554341228825450318472644752873376350864814533136495038872492824683496525993675693670580939615639463931675798405120 : Int) = (-835402760725099912836776991653447441863956857834622908778941706553244116958133918328490439365097730092568562779172712071080711768274610424492941 : Int) * 951273965181414893875242703036709542704397236199014359489658349295183259143773531357862540075353511717097381109764550968445 * 1620910320862682188846630529875910868245765090063694528950574675270172962906627299007774498564936699305198735138734116187923127892786335159681024 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P02LogY) * q11EdgeS002G019082P02LogP6) / ((1 : Rat) - (q11EdgeS002G019082P02LogY ^ 2))))) = N3.frac (-835402760725099912836776991653447441863956857834622908778941706553244116958133918328490439365097730092568562779172712071080711768274610424492941) (8104551604313410944233152649379554341228825450318472644752873376350864814533136495038872492824683496525993675693670580939615639463931675798405120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8104551604313410944233152649379554341228825450318472644752873376350864814533136495038872492824683496525993675693670580939615639463931675798405120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (991821512848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8104551604313410944233152649379554341228825450318472644752873376350864814533136495038872492824683496525993675693670580939615639463931675798405120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-835402760725099912836776991653447441863956857834622908778941706553244116958133918328490439365097730092568562779172712071080711768274610424492941 : Int) * 991821512848 + (1 : Int) * 8104551604313410944233152649379554341228825450318472644752873376350864814533136495038872492824683496525993675693670580939615639463931675798405120) * (8104551604313410944233152649379554341228825450318472644752873376350864814533136495038872492824683496525993675693670580939615639463931675798405120 : Int) = (-835402760716928531696796152301044485636746243087889905729206598510359177237261604831792038806672829928394297362245339959253337902935417618543501 : Int) * 8104551604313410944233152649379554341228825450318472644752873376350864814533136495038872492824683496525993675693670580939615639463931675798405120 * 991821512848 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P02LogY) * q11EdgeS002G019082P02LogP6) / ((1 : Rat) - (q11EdgeS002G019082P02LogY ^ 2))))) + ((q11EdgeS002G019082P02LogUp - q11EdgeS002G019082P02LogDown) / q11EdgeS002G019082P02LogDown)) = N3.frac (-835402760716928531696796152301044485636746243087889905729206598510359177237261604831792038806672829928394297362245339959253337902935417618543501) (8104551604313410944233152649379554341228825450318472644752873376350864814533136495038872492824683496525993675693670580939615639463931675798405120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G019082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8104551604313410944233152649379554341228825450318472644752873376350864814533136495038872492824683496525993675693670580939615639463931675798405120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (772910271102276892112078919351535257456667466194007172084128701815687638715089463714492081911533689167594306535117204755746425577538650112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-835402760716928531696796152301044485636746243087889905729206598510359177237261604831792038806672829928394297362245339959253337902935417618543501 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 8104551604313410944233152649379554341228825450318472644752873376350864814533136495038872492824683496525993675693670580939615639463931675798405120) * (772910271102276892112078919351535257456667466194007172084128701815687638715089463714492081911533689167594306535117204755746425577538650112000000000000000000000 : Int) = (991810934805671314639925029734051666536637496066828591131645780595172410011595752330976245366331608768062887118138369343535076342630412368143112331640399381507 : Int) * 8104551604313410944233152649379554341228825450318472644752873376350864814533136495038872492824683496525993675693670580939615639463931675798405120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P02LogY) * q11EdgeS002G019082P02LogP6) / ((1 : Rat) - (q11EdgeS002G019082P02LogY ^ 2))))) + ((q11EdgeS002G019082P02LogUp - q11EdgeS002G019082P02LogDown) / q11EdgeS002G019082P02LogDown)) + ((q11EdgeS002G019082P02LogK : Rat) * L2.hi)) = N3.frac (991810934805671314639925029734051666536637496066828591131645780595172410011595752330976245366331608768062887118138369343535076342630412368143112331640399381507) (772910271102276892112078919351535257456667466194007172084128701815687638715089463714492081911533689167594306535117204755746425577538650112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (772910271102276892112078919351535257456667466194007172084128701815687638715089463714492081911533689167594306535117204755746425577538650112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1410911067099 : Int) * 772910271102276892112078919351535257456667466194007172084128701815687638715089463714492081911533689167594306535117204755746425577538650112000000000000000000000 ≤ (991810934804891975527407444689638641241658908376137694144142537064828055102759318594354225937172878233789510094979615313064427192954595353952886608476044737533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 672116161557551602307898350736880651035229640260033623486082945616660854165335643137317355214284045305496519441497217826501381046229365811447948067107512516608 rfl
  have hInt115 : (991810934804891975527407444689638641241658908376137694144142537064828055102759318594354225937172878233789510094979615313064427192954595353952886608476044737533 : Int) * 1099511627776 < ((1410911067099 : Int)+1) * 772910271102276892112078919351535257456667466194007172084128701815687638715089463714492081911533689167594306535117204755746425577538650112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100794109544725289804180568614654606421437825933973548598045756199026784549753820577174726697249643862097787093619986929245044531309284300552051932892487483391 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P02LogY) * q11EdgeS002G019082P02LogP6) / ((1 : Rat) - (q11EdgeS002G019082P02LogY ^ 2))))) + ((q11EdgeS002G019082P02LogK : Rat) * L2.lo))) = N3.frac (1410911067099) 1099511627776 := root129_rdn_cert (1410911067099 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (772910271102276892112078919351535257456667466194007172084128701815687638715089463714492081911533689167594306535117204755746425577538650112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1410911067101 : Int)-1) * 772910271102276892112078919351535257456667466194007172084128701815687638715089463714492081911533689167594306535117204755746425577538650112000000000000000000000 < (991810934805671314639925029734051666536637496066828591131645780595172410011595752330976245366331608768062887118138369343535076342630412368143112331640399381507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 756098306648987859802898127923914904435667122861252475530616759428376559338284825621439401323425284251741106213164163022202783443701891084754272243505201938431 rfl
  have hInt119 : (991810934805671314639925029734051666536637496066828591131645780595172410011595752330976245366331608768062887118138369343535076342630412368143112331640399381507 : Int) * 1099511627776 ≤ (1410911067101 : Int) * 772910271102276892112078919351535257456667466194007172084128701815687638715089463714492081911533689167594306535117204755746425577538650112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16811964453289032309180791427620353021000343332754696553511942387311079376804638093052680588108404915853200321953041733543642133836759027245727756494798061568 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P02LogY) * q11EdgeS002G019082P02LogP6) / ((1 : Rat) - (q11EdgeS002G019082P02LogY ^ 2))))) + ((q11EdgeS002G019082P02LogUp - q11EdgeS002G019082P02LogDown) / q11EdgeS002G019082P02LogDown)) + ((q11EdgeS002G019082P02LogK : Rat) * L2.hi))) = N3.frac (1410911067101) 1099511627776 := root129_rup_cert (1410911067101 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G019082P02LogPositive.lo = N3.frac (1410911067099) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G019082P02LogPositive.hi = N3.frac (1410911067101) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1410911067099 : Int) * 1099511627776 = (1410911067099 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G019082P02LogY) * q11EdgeS002G019082P02LogP6) / ((1 : Rat) - (q11EdgeS002G019082P02LogY ^ 2))))) + ((q11EdgeS002G019082P02LogK : Rat) * L2.lo))) = q11EdgeS002G019082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1410911067101 : Int) * 1099511627776 = (1410911067101 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G019082P02LogY * q11EdgeS002G019082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G019082P02LogY) * q11EdgeS002G019082P02LogP6) / ((1 : Rat) - (q11EdgeS002G019082P02LogY ^ 2))))) + ((q11EdgeS002G019082P02LogUp - q11EdgeS002G019082P02LogDown) / q11EdgeS002G019082P02LogDown)) + ((q11EdgeS002G019082P02LogK : Rat) * L2.hi))) = q11EdgeS002G019082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G019082P02LogValue : QI := ⟨((1410911067099 : Rat) / 1099511627776), ((1410911067101 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G019082P02LogValue_exact : logI q11EdgeS002G019082P02LogArgument = q11EdgeS002G019082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G019082P02LogArgument q11EdgeS002G019082P02LogK q11EdgeS002G019082P02LogPositive q11EdgeS002G019082P02LogValue q11EdgeS002G019082P02LogK_exact q11EdgeS002G019082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P02LogArgument = N3.frac (5703971528855941408215131051259845034784841) (1580824508048140089032503051281396025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1580824508048140089032503051281396025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580824508048140089032503051281396024999999 rfl
  have hInt7 : (0 : Int) * 1580824508048140089032503051281396025000000 < (5703971528855941408215131051259845034784841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5703971528855941408215131051259845034784840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G019082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082P02LogPositive.lo = N3.frac (1410911067099) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G019082P02LogPositive.hi = N3.frac (1410911067101) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G019082P02LogValue.lo = N3.frac (1410911067099) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G019082P02LogValue.hi = N3.frac (1410911067101) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1410911067099 : Int) * 1099511627776 = (1410911067099 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G019082P02LogPositive.lo = q11EdgeS002G019082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1410911067101 : Int) * 1099511627776 = (1410911067101 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G019082P02LogPositive.hi = q11EdgeS002G019082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G019082P02AtanMagnitude : Rat := ((2378248053668731608221 : Rat) / 218878331675000000000)
def q11EdgeS002G019082P02AtanReduced : Rat := ((218878331675000000000 : Rat) / 2378248053668731608221)
def q11EdgeS002G019082P02AtanRatio : Rat := ((218878331675000000000 : Rat) / 2378248053668731608221)
def q11EdgeS002G019082P02AtanDown : Rat := ((101191829159 : Rat) / 1099511627776)
def q11EdgeS002G019082P02AtanUp : Rat := ((12648978645 : Rat) / 137438953472)
def q11EdgeS002G019082P02AtanIndex : Nat := 0
theorem q11EdgeS002G019082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G019082P02AtanArgument = q11EdgeS002G019082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G019082P02AtanArgument = N3.frac (2378248053668731608221) (218878331675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (0 : Int) * 218878331675000000000 ≤ (2378248053668731608221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2378248053668731608221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G019082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G019082P02AtanMagnitude = N3.frac (2378248053668731608221) (218878331675000000000) := rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2378248053668731608221 : Int) * 218878331675000000000 = (2378248053668731608221 : Int) * 218878331675000000000 := rfl
  have hBridge11 : q11EdgeS002G019082P02AtanArgument = q11EdgeS002G019082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G019082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G019082P02AtanMagnitude = q11EdgeS002G019082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G019082P02AtanMagnitude = N3.frac (2378248053668731608221) (218878331675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (1 : Int) * 218878331675000000000 < (2378248053668731608221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2159369721993731608220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G019082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2378248053668731608221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2378248053668731608221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 218878331675000000000 * (2378248053668731608221 : Int) = (218878331675000000000 : Int) * 1 * (2378248053668731608221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G019082P02AtanMagnitude) = N3.frac (218878331675000000000) (2378248053668731608221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G019082P02AtanReduced = N3.frac (218878331675000000000) (2378248053668731608221) := rfl
  have hInt14 : (2378248053668731608221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2378248053668731608221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (218878331675000000000 : Int) * 2378248053668731608221 = (218878331675000000000 : Int) * 2378248053668731608221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G019082P02AtanMagnitude) = q11EdgeS002G019082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G019082P02AtanIndex_exact : atIdx q11EdgeS002G019082P02AtanReduced = q11EdgeS002G019082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G019082P02AtanReduced = N3.frac (218878331675000000000) (2378248053668731608221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2378248053668731608221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2378248053668731608220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (218878331675000000000 : Int) * 8 < (1 : Int) * 2378248053668731608221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627221400268731608220 rfl
  have hBridge13 : q11EdgeS002G019082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G019082P02AtanIndex]
theorem q11EdgeS002G019082P02AtanRatio_exact : (q11EdgeS002G019082P02AtanReduced - (q11EdgeS002G019082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G019082P02AtanReduced * ((q11EdgeS002G019082P02AtanIndex : Rat) / 4)) = q11EdgeS002G019082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G019082P02AtanReduced = N3.frac (218878331675000000000) (2378248053668731608221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G019082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G019082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G019082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G019082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2378248053668731608221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2378248053668731608221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((218878331675000000000 : Int) * 1 - (0 : Int) * 2378248053668731608221) * (2378248053668731608221 : Int) = (218878331675000000000 : Int) * 2378248053668731608221 * 1 := rfl
  have hBridge16 : (q11EdgeS002G019082P02AtanReduced - ((q11EdgeS002G019082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (218878331675000000000) (2378248053668731608221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2378248053668731608221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (218878331675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2378248053668731608221 * 1 := rfl
  have hBridge22 : (q11EdgeS002G019082P02AtanReduced * ((q11EdgeS002G019082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G019082P02AtanReduced * ((q11EdgeS002G019082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2378248053668731608221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2378248053668731608221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (218878331675000000000 : Int) * 1 * (2378248053668731608221 : Int) = (218878331675000000000 : Int) * 2378248053668731608221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082P02AtanReduced - ((q11EdgeS002G019082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082P02AtanReduced * ((q11EdgeS002G019082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (218878331675000000000) (2378248053668731608221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G019082P02AtanRatio = N3.frac (218878331675000000000) (2378248053668731608221) := rfl
  have hInt35 : (2378248053668731608221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2378248053668731608221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (218878331675000000000 : Int) * 2378248053668731608221 = (218878331675000000000 : Int) * 2378248053668731608221 := rfl
  have hBridge38 : ((q11EdgeS002G019082P02AtanReduced - ((q11EdgeS002G019082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082P02AtanReduced * ((q11EdgeS002G019082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G019082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G019082P02AtanDown_exact : rdn q11EdgeS002G019082P02AtanRatio = q11EdgeS002G019082P02AtanDown := by
  have hBridge1 : q11EdgeS002G019082P02AtanRatio = N3.frac (218878331675000000000) (2378248053668731608221) := rfl
  have hInt2 : 0 < (2378248053668731608221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (101191829159 : Int) * 2378248053668731608221 ≤ (218878331675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 303918525477248083861 rfl
  have hInt4 : (218878331675000000000 : Int) * 1099511627776 < ((101191829159 : Int)+1) * 2378248053668731608221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2074329528191483524359 rfl
  have hBridge5 : (rdn q11EdgeS002G019082P02AtanRatio) = N3.frac (101191829159) 1099511627776 := root129_rdn_cert (101191829159 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082P02AtanDown = N3.frac (101191829159) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101191829159 : Int) * 1099511627776 = (101191829159 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G019082P02AtanRatio) = q11EdgeS002G019082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G019082P02AtanUp_exact : rup q11EdgeS002G019082P02AtanRatio = q11EdgeS002G019082P02AtanUp := by
  have hBridge1 : q11EdgeS002G019082P02AtanRatio = N3.frac (218878331675000000000) (2378248053668731608221) := rfl
  have hInt2 : 0 < (2378248053668731608221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((101191829160 : Int)-1) * 2378248053668731608221 < (218878331675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303918525477248083860 rfl
  have hInt4 : (218878331675000000000 : Int) * 1099511627776 ≤ (101191829160 : Int) * 2378248053668731608221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2074329528191483524360 rfl
  have hBridge5 : (rup q11EdgeS002G019082P02AtanRatio) = N3.frac (101191829160) 1099511627776 := root129_rup_cert (101191829160 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082P02AtanUp = N3.frac (12648978645) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101191829160 : Int) * 137438953472 = (12648978645 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G019082P02AtanRatio) = q11EdgeS002G019082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G019082P02AtanH0 : Rat := ((8922361222188411763078201452871687915054144651676922789814036524568847132215281111327582728931116666634806856421749799930933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G019082P02AtanH1 : Rat := ((2454602535098396645154072478311376249356698743024427039394059523767359493520045835062633396440858747 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G019082P02AtanH2 : Rat := ((1217065575303745149955390240696296561787481328339519020175929190036382017493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G019082P02AtanH3 : Rat := ((143742073912393309349040133029249015060777169737055 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G019082P02AtanH4 : Rat := ((13206025939164022737942407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G019082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082P02AtanP1 : Rat := ((10239786288544242647281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G019082P02AtanP2 : Rat := ((104853223235058675738241808624975430976692961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G019082P02AtanP3 : Rat := ((1073674597592022424489280741799490441386601036722258036505358489041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G019082P02AtanP4 : Rat := ((10994198422781048545785697015171652742422151112272261219193674103530083511825600066947521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G019082P02AtanP5 : Rat := ((112578242263128119379745673201272600797794739176073324088451220594825959342240652530600081401013937657940340401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G019082P02AtanP6 : Rat := ((1152777141514391285407473413641024026714922529050015763119543974480226220714885120582892740161217008287866248748747569397802517099681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G019082P02AtanH6_exact : hsum (-q11EdgeS002G019082P02AtanDown ^ 2) 6 0 = q11EdgeS002G019082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G019082P02AtanDown = N3.frac (101191829159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101191829159 : Int) * (101191829159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10239786288544242647281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P02AtanDown ^ 2) = (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) := pow_two q11EdgeS002G019082P02AtanDown
  have hBridge8 : (q11EdgeS002G019082P02AtanDown ^ 2) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P02AtanDown ^ 2)) = N3.frac (-10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G019082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G019082P02AtanH5_exact : hsum (-q11EdgeS002G019082P02AtanDown ^ 2) 5 1 = q11EdgeS002G019082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G019082P02AtanDown = N3.frac (101191829159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101191829159 : Int) * (101191829159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10239786288544242647281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P02AtanDown ^ 2) = (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) := pow_two q11EdgeS002G019082P02AtanDown
  have hBridge8 : (q11EdgeS002G019082P02AtanDown ^ 2) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P02AtanDown ^ 2)) = N3.frac (-10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10239786288544242647281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P02AtanDown ^ 2)) * q11EdgeS002G019082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082P02AtanDown ^ 2)) * q11EdgeS002G019082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082P02AtanDown ^ 2)) * q11EdgeS002G019082P02AtanH6)) = q11EdgeS002G019082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P02AtanDown ^ 2) 5 0 q11EdgeS002G019082P02AtanH6 q11EdgeS002G019082P02AtanH5 q11EdgeS002G019082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ebfdd0fb0ec5108b : q11EdgeS002G019082P02AtanH4 = N3.frac (13206025939164022737942407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P02AtanH4_exact : hsum (-q11EdgeS002G019082P02AtanDown ^ 2) 4 2 = q11EdgeS002G019082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G019082P02AtanDown = N3.frac (101191829159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101191829159 : Int) * (101191829159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10239786288544242647281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P02AtanDown ^ 2) = (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) := pow_two q11EdgeS002G019082P02AtanDown
  have hBridge8 : (q11EdgeS002G019082P02AtanDown ^ 2) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P02AtanDown ^ 2)) = N3.frac (-10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P02AtanH4 = N3.frac (13206025939164022737942407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ebfdd0fb0ec5108b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10239786288544242647281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10239786288544242647281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P02AtanDown ^ 2)) * q11EdgeS002G019082P02AtanH5) = N3.frac (-10239786288544242647281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10239786288544242647281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13206025939164022737942407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082P02AtanDown ^ 2)) * q11EdgeS002G019082P02AtanH5)) = N3.frac (13206025939164022737942407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13206025939164022737942407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13206025939164022737942407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082P02AtanDown ^ 2)) * q11EdgeS002G019082P02AtanH5)) = q11EdgeS002G019082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P02AtanDown ^ 2) 4 1 q11EdgeS002G019082P02AtanH5 q11EdgeS002G019082P02AtanH4 q11EdgeS002G019082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9b3662ff6ecc239a : q11EdgeS002G019082P02AtanH3 = N3.frac (143742073912393309349040133029249015060777169737055) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P02AtanH3_exact : hsum (-q11EdgeS002G019082P02AtanDown ^ 2) 3 3 = q11EdgeS002G019082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G019082P02AtanDown = N3.frac (101191829159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101191829159 : Int) * (101191829159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10239786288544242647281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P02AtanDown ^ 2) = (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) := pow_two q11EdgeS002G019082P02AtanDown
  have hBridge8 : (q11EdgeS002G019082P02AtanDown ^ 2) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P02AtanDown ^ 2)) = N3.frac (-10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P02AtanH3 = N3.frac (143742073912393309349040133029249015060777169737055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b3662ff6ecc239a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P02AtanH4 = N3.frac (13206025939164022737942407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ebfdd0fb0ec5108b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10239786288544242647281 : Int) * (13206025939164022737942407 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-135226883338011364732095058523286269308593145367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P02AtanDown ^ 2)) * q11EdgeS002G019082P02AtanH4) = N3.frac (-135226883338011364732095058523286269308593145367) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-135226883338011364732095058523286269308593145367 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143742073912393309349040133029249015060777169737055 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082P02AtanDown ^ 2)) * q11EdgeS002G019082P02AtanH4)) = N3.frac (143742073912393309349040133029249015060777169737055) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143742073912393309349040133029249015060777169737055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143742073912393309349040133029249015060777169737055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082P02AtanDown ^ 2)) * q11EdgeS002G019082P02AtanH4)) = q11EdgeS002G019082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P02AtanDown ^ 2) 3 2 q11EdgeS002G019082P02AtanH4 q11EdgeS002G019082P02AtanH3 q11EdgeS002G019082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d0955ea3314899f9 : q11EdgeS002G019082P02AtanH2 = N3.frac (1217065575303745149955390240696296561787481328339519020175929190036382017493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P02AtanH2_exact : hsum (-q11EdgeS002G019082P02AtanDown ^ 2) 2 4 = q11EdgeS002G019082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G019082P02AtanDown = N3.frac (101191829159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101191829159 : Int) * (101191829159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10239786288544242647281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P02AtanDown ^ 2) = (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) := pow_two q11EdgeS002G019082P02AtanDown
  have hBridge8 : (q11EdgeS002G019082P02AtanDown ^ 2) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P02AtanDown ^ 2)) = N3.frac (-10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P02AtanH2 = N3.frac (1217065575303745149955390240696296561787481328339519020175929190036382017493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d0955ea3314899f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P02AtanH3 = N3.frac (143742073912393309349040133029249015060777169737055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b3662ff6ecc239a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10239786288544242647281 : Int) * (143742073912393309349040133029249015060777169737055 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1471888117535038089166985463709193936193002439056983560468781491880697455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P02AtanDown ^ 2)) * q11EdgeS002G019082P02AtanH3) = N3.frac (-1471888117535038089166985463709193936193002439056983560468781491880697455) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1471888117535038089166985463709193936193002439056983560468781491880697455 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217065575303745149955390240696296561787481328339519020175929190036382017493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082P02AtanDown ^ 2)) * q11EdgeS002G019082P02AtanH3)) = N3.frac (1217065575303745149955390240696296561787481328339519020175929190036382017493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217065575303745149955390240696296561787481328339519020175929190036382017493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217065575303745149955390240696296561787481328339519020175929190036382017493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082P02AtanDown ^ 2)) * q11EdgeS002G019082P02AtanH3)) = q11EdgeS002G019082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P02AtanDown ^ 2) 2 3 q11EdgeS002G019082P02AtanH3 q11EdgeS002G019082P02AtanH2 q11EdgeS002G019082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e5c2b73ecc35316c : q11EdgeS002G019082P02AtanH1 = N3.frac (2454602535098396645154072478311376249356698743024427039394059523767359493520045835062633396440858747) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P02AtanH1_exact : hsum (-q11EdgeS002G019082P02AtanDown ^ 2) 1 5 = q11EdgeS002G019082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G019082P02AtanDown = N3.frac (101191829159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101191829159 : Int) * (101191829159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10239786288544242647281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P02AtanDown ^ 2) = (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) := pow_two q11EdgeS002G019082P02AtanDown
  have hBridge8 : (q11EdgeS002G019082P02AtanDown ^ 2) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P02AtanDown ^ 2)) = N3.frac (-10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P02AtanH1 = N3.frac (2454602535098396645154072478311376249356698743024427039394059523767359493520045835062633396440858747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5c2b73ecc35316c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P02AtanH2 = N3.frac (1217065575303745149955390240696296561787481328339519020175929190036382017493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d0955ea3314899f9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10239786288544242647281 : Int) * (1217065575303745149955390240696296561787481328339519020175929190036382017493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12462491390254500012177592314456443009424980297506909894773533267304289756594000213887813970886533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P02AtanDown ^ 2)) * q11EdgeS002G019082P02AtanH2) = N3.frac (-12462491390254500012177592314456443009424980297506909894773533267304289756594000213887813970886533) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12462491390254500012177592314456443009424980297506909894773533267304289756594000213887813970886533 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454602535098396645154072478311376249356698743024427039394059523767359493520045835062633396440858747 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082P02AtanDown ^ 2)) * q11EdgeS002G019082P02AtanH2)) = N3.frac (2454602535098396645154072478311376249356698743024427039394059523767359493520045835062633396440858747) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454602535098396645154072478311376249356698743024427039394059523767359493520045835062633396440858747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454602535098396645154072478311376249356698743024427039394059523767359493520045835062633396440858747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082P02AtanDown ^ 2)) * q11EdgeS002G019082P02AtanH2)) = q11EdgeS002G019082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P02AtanDown ^ 2) 1 4 q11EdgeS002G019082P02AtanH2 q11EdgeS002G019082P02AtanH1 q11EdgeS002G019082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9b485eaab25b5ec5 : q11EdgeS002G019082P02AtanH0 = N3.frac (8922361222188411763078201452871687915054144651676922789814036524568847132215281111327582728931116666634806856421749799930933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P02AtanH0_exact : hsum (-q11EdgeS002G019082P02AtanDown ^ 2) 0 6 = q11EdgeS002G019082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G019082P02AtanDown = N3.frac (101191829159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101191829159 : Int) * (101191829159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10239786288544242647281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P02AtanDown ^ 2) = (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) := pow_two q11EdgeS002G019082P02AtanDown
  have hBridge8 : (q11EdgeS002G019082P02AtanDown ^ 2) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P02AtanDown ^ 2)) = N3.frac (-10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P02AtanH0 = N3.frac (8922361222188411763078201452871687915054144651676922789814036524568847132215281111327582728931116666634806856421749799930933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9b485eaab25b5ec5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P02AtanH1 = N3.frac (2454602535098396645154072478311376249356698743024427039394059523767359493520045835062633396440858747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5c2b73ecc35316c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10239786288544242647281 : Int) * (2454602535098396645154072478311376249356698743024427039394059523767359493520045835062633396440858747 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-25134605382726500079558478118748229498285920476336682144198145844496878073073628064138420184560919290597634463820264616907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P02AtanDown ^ 2)) * q11EdgeS002G019082P02AtanH1) = N3.frac (-25134605382726500079558478118748229498285920476336682144198145844496878073073628064138420184560919290597634463820264616907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-25134605382726500079558478118748229498285920476336682144198145844496878073073628064138420184560919290597634463820264616907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8922361222188411763078201452871687915054144651676922789814036524568847132215281111327582728931116666634806856421749799930933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082P02AtanDown ^ 2)) * q11EdgeS002G019082P02AtanH1)) = N3.frac (8922361222188411763078201452871687915054144651676922789814036524568847132215281111327582728931116666634806856421749799930933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8922361222188411763078201452871687915054144651676922789814036524568847132215281111327582728931116666634806856421749799930933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8922361222188411763078201452871687915054144651676922789814036524568847132215281111327582728931116666634806856421749799930933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082P02AtanDown ^ 2)) * q11EdgeS002G019082P02AtanH1)) = q11EdgeS002G019082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P02AtanDown ^ 2) 0 5 q11EdgeS002G019082P02AtanH1 q11EdgeS002G019082P02AtanH0 q11EdgeS002G019082P02AtanH1_exact hBridge33
theorem q11EdgeS002G019082P02AtanP0_exact : (q11EdgeS002G019082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G019082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G019082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6fd9feb20de53e27 : q11EdgeS002G019082P02AtanP1 = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G019082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P02AtanP1_exact : (q11EdgeS002G019082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G019082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G019082P02AtanP1 = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6fd9feb20de53e27
  have hBridge2 : q11EdgeS002G019082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082P02AtanDown = N3.frac (101191829159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101191829159 : Int) * (101191829159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10239786288544242647281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P02AtanDown ^ 2) = (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) := pow_two q11EdgeS002G019082P02AtanDown
  have hBridge10 : (q11EdgeS002G019082P02AtanDown ^ 2) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10239786288544242647281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10239786288544242647281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P02AtanP0 * (q11EdgeS002G019082P02AtanDown ^ 2)) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10239786288544242647281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10239786288544242647281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P02AtanP0 * (q11EdgeS002G019082P02AtanDown ^ 2)) = q11EdgeS002G019082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P02AtanDown ^ 2) 0 q11EdgeS002G019082P02AtanP0 q11EdgeS002G019082P02AtanP1 q11EdgeS002G019082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6e2e69b73b9f075c : q11EdgeS002G019082P02AtanP2 = N3.frac (104853223235058675738241808624975430976692961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G019082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P02AtanP2_exact : (q11EdgeS002G019082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G019082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G019082P02AtanP2 = N3.frac (104853223235058675738241808624975430976692961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e2e69b73b9f075c
  have hBridge2 : q11EdgeS002G019082P02AtanP1 = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6fd9feb20de53e27
  have hBridge3 : q11EdgeS002G019082P02AtanDown = N3.frac (101191829159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101191829159 : Int) * (101191829159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10239786288544242647281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P02AtanDown ^ 2) = (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) := pow_two q11EdgeS002G019082P02AtanDown
  have hBridge10 : (q11EdgeS002G019082P02AtanDown ^ 2) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10239786288544242647281 : Int) * (10239786288544242647281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (104853223235058675738241808624975430976692961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P02AtanP1 * (q11EdgeS002G019082P02AtanDown ^ 2)) = N3.frac (104853223235058675738241808624975430976692961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104853223235058675738241808624975430976692961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (104853223235058675738241808624975430976692961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P02AtanP1 * (q11EdgeS002G019082P02AtanDown ^ 2)) = q11EdgeS002G019082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P02AtanDown ^ 2) 1 q11EdgeS002G019082P02AtanP1 q11EdgeS002G019082P02AtanP2 q11EdgeS002G019082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0de60a15b1ada768 : q11EdgeS002G019082P02AtanP3 = N3.frac (1073674597592022424489280741799490441386601036722258036505358489041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G019082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P02AtanP3_exact : (q11EdgeS002G019082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G019082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G019082P02AtanP3 = N3.frac (1073674597592022424489280741799490441386601036722258036505358489041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0de60a15b1ada768
  have hBridge2 : q11EdgeS002G019082P02AtanP2 = N3.frac (104853223235058675738241808624975430976692961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e2e69b73b9f075c
  have hBridge3 : q11EdgeS002G019082P02AtanDown = N3.frac (101191829159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101191829159 : Int) * (101191829159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10239786288544242647281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P02AtanDown ^ 2) = (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) := pow_two q11EdgeS002G019082P02AtanDown
  have hBridge10 : (q11EdgeS002G019082P02AtanDown ^ 2) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104853223235058675738241808624975430976692961 : Int) * (10239786288544242647281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1073674597592022424489280741799490441386601036722258036505358489041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P02AtanP2 * (q11EdgeS002G019082P02AtanDown ^ 2)) = N3.frac (1073674597592022424489280741799490441386601036722258036505358489041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1073674597592022424489280741799490441386601036722258036505358489041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1073674597592022424489280741799490441386601036722258036505358489041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P02AtanP2 * (q11EdgeS002G019082P02AtanDown ^ 2)) = q11EdgeS002G019082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P02AtanDown ^ 2) 2 q11EdgeS002G019082P02AtanP2 q11EdgeS002G019082P02AtanP3 q11EdgeS002G019082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_913b620497a6786c : q11EdgeS002G019082P02AtanP4 = N3.frac (10994198422781048545785697015171652742422151112272261219193674103530083511825600066947521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G019082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P02AtanP4_exact : (q11EdgeS002G019082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G019082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G019082P02AtanP4 = N3.frac (10994198422781048545785697015171652742422151112272261219193674103530083511825600066947521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_913b620497a6786c
  have hBridge2 : q11EdgeS002G019082P02AtanP3 = N3.frac (1073674597592022424489280741799490441386601036722258036505358489041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0de60a15b1ada768
  have hBridge3 : q11EdgeS002G019082P02AtanDown = N3.frac (101191829159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101191829159 : Int) * (101191829159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10239786288544242647281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P02AtanDown ^ 2) = (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) := pow_two q11EdgeS002G019082P02AtanDown
  have hBridge10 : (q11EdgeS002G019082P02AtanDown ^ 2) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1073674597592022424489280741799490441386601036722258036505358489041 : Int) * (10239786288544242647281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10994198422781048545785697015171652742422151112272261219193674103530083511825600066947521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P02AtanP3 * (q11EdgeS002G019082P02AtanDown ^ 2)) = N3.frac (10994198422781048545785697015171652742422151112272261219193674103530083511825600066947521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10994198422781048545785697015171652742422151112272261219193674103530083511825600066947521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10994198422781048545785697015171652742422151112272261219193674103530083511825600066947521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P02AtanP3 * (q11EdgeS002G019082P02AtanDown ^ 2)) = q11EdgeS002G019082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P02AtanDown ^ 2) 3 q11EdgeS002G019082P02AtanP3 q11EdgeS002G019082P02AtanP4 q11EdgeS002G019082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f1142bcb8da01b1f : q11EdgeS002G019082P02AtanP5 = N3.frac (112578242263128119379745673201272600797794739176073324088451220594825959342240652530600081401013937657940340401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G019082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P02AtanP5_exact : (q11EdgeS002G019082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G019082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G019082P02AtanP5 = N3.frac (112578242263128119379745673201272600797794739176073324088451220594825959342240652530600081401013937657940340401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1142bcb8da01b1f
  have hBridge2 : q11EdgeS002G019082P02AtanP4 = N3.frac (10994198422781048545785697015171652742422151112272261219193674103530083511825600066947521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_913b620497a6786c
  have hBridge3 : q11EdgeS002G019082P02AtanDown = N3.frac (101191829159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101191829159 : Int) * (101191829159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10239786288544242647281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P02AtanDown ^ 2) = (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) := pow_two q11EdgeS002G019082P02AtanDown
  have hBridge10 : (q11EdgeS002G019082P02AtanDown ^ 2) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10994198422781048545785697015171652742422151112272261219193674103530083511825600066947521 : Int) * (10239786288544242647281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (112578242263128119379745673201272600797794739176073324088451220594825959342240652530600081401013937657940340401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P02AtanP4 * (q11EdgeS002G019082P02AtanDown ^ 2)) = N3.frac (112578242263128119379745673201272600797794739176073324088451220594825959342240652530600081401013937657940340401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112578242263128119379745673201272600797794739176073324088451220594825959342240652530600081401013937657940340401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (112578242263128119379745673201272600797794739176073324088451220594825959342240652530600081401013937657940340401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P02AtanP4 * (q11EdgeS002G019082P02AtanDown ^ 2)) = q11EdgeS002G019082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P02AtanDown ^ 2) 4 q11EdgeS002G019082P02AtanP4 q11EdgeS002G019082P02AtanP5 q11EdgeS002G019082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c72fabf1617be622 : q11EdgeS002G019082P02AtanP6 = N3.frac (1152777141514391285407473413641024026714922529050015763119543974480226220714885120582892740161217008287866248748747569397802517099681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G019082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P02AtanP6_exact : (q11EdgeS002G019082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G019082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G019082P02AtanP6 = N3.frac (1152777141514391285407473413641024026714922529050015763119543974480226220714885120582892740161217008287866248748747569397802517099681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c72fabf1617be622
  have hBridge2 : q11EdgeS002G019082P02AtanP5 = N3.frac (112578242263128119379745673201272600797794739176073324088451220594825959342240652530600081401013937657940340401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f1142bcb8da01b1f
  have hBridge3 : q11EdgeS002G019082P02AtanDown = N3.frac (101191829159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101191829159 : Int) * (101191829159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10239786288544242647281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P02AtanDown ^ 2) = (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanDown) := pow_two q11EdgeS002G019082P02AtanDown
  have hBridge10 : (q11EdgeS002G019082P02AtanDown ^ 2) = N3.frac (10239786288544242647281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112578242263128119379745673201272600797794739176073324088451220594825959342240652530600081401013937657940340401 : Int) * (10239786288544242647281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1152777141514391285407473413641024026714922529050015763119543974480226220714885120582892740161217008287866248748747569397802517099681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P02AtanP5 * (q11EdgeS002G019082P02AtanDown ^ 2)) = N3.frac (1152777141514391285407473413641024026714922529050015763119543974480226220714885120582892740161217008287866248748747569397802517099681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1152777141514391285407473413641024026714922529050015763119543974480226220714885120582892740161217008287866248748747569397802517099681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1152777141514391285407473413641024026714922529050015763119543974480226220714885120582892740161217008287866248748747569397802517099681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P02AtanP5 * (q11EdgeS002G019082P02AtanDown ^ 2)) = q11EdgeS002G019082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P02AtanDown ^ 2) 5 q11EdgeS002G019082P02AtanP5 q11EdgeS002G019082P02AtanP6 q11EdgeS002G019082P02AtanP5_exact hBridge19
def q11EdgeS002G019082P02AtanSeries : QI := ⟨((14189537936764346121763495457048770363378876498772396963137716209181325924160541090204553412357127107580684492599328506676010405508114054594564045447751111323201 : Rat) / (45045 * 2 ^ 520)), ((14189537936905773680991487622932339732608378404526056060773469792080774849260709925169013007187500718906036166120090833368728823285034500835762757954135962374591 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G019082P02AtanShifted : QI := ⟨((14189537936764346121763495457048770363378876498772396963137716209181325924160541090204553412357127107580684492599328506676010405508114054594564045447751111323201 : Rat) / (45045 * 2 ^ 520)), ((14189537936905773680991487622932339732608378404526056060773469792080774849260709925169013007187500718906036166120090833368728823285034500835762757954135962374591 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G019082P02AtanPositive : QI := ⟨((4361630637850116092823827131202574554274062939042831080682066395142553085353909822000278528117486382976892475678542275044904256344108694379810899545828732954547833098040530557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4361630637852813609455927316451617592752111286696987050136173829713568193567632105387691392355667347513464043615530159142291554902219762807219196367041557615854853147344218499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G019082P02AtanValue : QI := ⟨((1626201257189 : Rat) / 1099511627776), ((1626201257191 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6f4bbd490e31325d : q11EdgeS002G019082P02AtanSeries.lo = N3.frac (14189537936764346121763495457048770363378876498772396963137716209181325924160541090204553412357127107580684492599328506676010405508114054594564045447751111323201) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5149256944ec7421 : q11EdgeS002G019082P02AtanSeries.hi = N3.frac (14189537936905773680991487622932339732608378404526056060773469792080774849260709925169013007187500718906036166120090833368728823285034500835762757954135962374591) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P02AtanSeries_exact : atser q11EdgeS002G019082P02AtanRatio = q11EdgeS002G019082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G019082P02AtanRatio q11EdgeS002G019082P02AtanDown q11EdgeS002G019082P02AtanUp q11EdgeS002G019082P02AtanH0 q11EdgeS002G019082P02AtanP6 q11EdgeS002G019082P02AtanSeries
    q11EdgeS002G019082P02AtanDown_exact q11EdgeS002G019082P02AtanUp_exact q11EdgeS002G019082P02AtanH0_exact q11EdgeS002G019082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P02AtanDown = N3.frac (101191829159) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082P02AtanUp = N3.frac (12648978645) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G019082P02AtanH0 = N3.frac (8922361222188411763078201452871687915054144651676922789814036524568847132215281111327582728931116666634806856421749799930933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9b485eaab25b5ec5
  have hBridge7 : q11EdgeS002G019082P02AtanP6 = N3.frac (1152777141514391285407473413641024026714922529050015763119543974480226220714885120582892740161217008287866248748747569397802517099681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c72fabf1617be622
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (101191829159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101191829159 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G019082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (101191829159 : Int) * (8922361222188411763078201452871687915054144651676922789814036524568847132215281111327582728931116666634806856421749799930933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (902870052490576203238955345375977433448123909827364733809695649374356885136715811426620411190436564409206930857991547806453402135475347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanH0) = N3.frac (902870052490576203238955345375977433448123909827364733809695649374356885136715811426620411190436564409206930857991547806453402135475347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (101191829159 : Int) * (1152777141514391285407473413641024026714922529050015763119543974480226220714885120582892740161217008287866248748747569397802517099681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (116651627562524649492831459374997043465150692555549409667849906759590907550252881970335196660415249620190848536025461557718928820371095925398279 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanP6) = N3.frac (116651627562524649492831459374997043465150692555549409667849906759590907550252881970335196660415249620190848536025461557718928820371095925398279) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (116651627562524649492831459374997043465150692555549409667849906759590907550252881970335196660415249620190848536025461557718928820371095925398279 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (116651627562524649492831459374997043465150692555549409667849906759590907550252881970335196660415249620190848536025461557718928820371095925398279 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanP6) / (13 : Rat)) = N3.frac (116651627562524649492831459374997043465150692555549409667849906759590907550252881970335196660415249620190848536025461557718928820371095925398279) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((902870052490576203238955345375977433448123909827364733809695649374356885136715811426620411190436564409206930857991547806453402135475347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (116651627562524649492831459374997043465150692555549409667849906759590907550252881970335196660415249620190848536025461557718928820371095925398279 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14189537936764346121763495457048770363378876498772396963137716209181325924160541090204553412357127107580684492599328506676010405508114054594564045447751111323201 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanH0) - ((q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanP6) / (13 : Rat))) = N3.frac (14189537936764346121763495457048770363378876498772396963137716209181325924160541090204553412357127107580684492599328506676010405508114054594564045447751111323201) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((902870052490576203238955345375977433448123909827364733809695649374356885136715811426620411190436564409206930857991547806453402135475347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (116651627562524649492831459374997043465150692555549409667849906759590907550252881970335196660415249620190848536025461557718928820371095925398279 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14189537936765154517542503752869755685392345228283610457437126166590324124014385055193876664829181530493541170279196429256365061956709046771289217142514121396671 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanH0) + ((q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanP6) / (13 : Rat))) = N3.frac (14189537936765154517542503752869755685392345228283610457437126166590324124014385055193876664829181530493541170279196429256365061956709046771289217142514121396671) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12648978645 : Int) * 1099511627776 - (101191829159 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G019082P02AtanUp - q11EdgeS002G019082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14189537936765154517542503752869755685392345228283610457437126166590324124014385055193876664829181530493541170279196429256365061956709046771289217142514121396671 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14189537936905773680991487622932339732608378404526056060773469792080774849260709925169013007187500718906036166120090833368728823285034500835762757954135962374591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanH0) + ((q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G019082P02AtanUp - q11EdgeS002G019082P02AtanDown)) = N3.frac (14189537936905773680991487622932339732608378404526056060773469792080774849260709925169013007187500718906036166120090833368728823285034500835762757954135962374591) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G019082P02AtanSeries.lo = N3.frac (14189537936764346121763495457048770363378876498772396963137716209181325924160541090204553412357127107580684492599328506676010405508114054594564045447751111323201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f4bbd490e31325d
  have hBridge52 : q11EdgeS002G019082P02AtanSeries.hi = N3.frac (14189537936905773680991487622932339732608378404526056060773469792080774849260709925169013007187500718906036166120090833368728823285034500835762757954135962374591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5149256944ec7421
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14189537936764346121763495457048770363378876498772396963137716209181325924160541090204553412357127107580684492599328506676010405508114054594564045447751111323201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14189537936764346121763495457048770363378876498772396963137716209181325924160541090204553412357127107580684492599328506676010405508114054594564045447751111323201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanH0) - ((q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanP6) / (13 : Rat))) = q11EdgeS002G019082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14189537936905773680991487622932339732608378404526056060773469792080774849260709925169013007187500718906036166120090833368728823285034500835762757954135962374591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14189537936905773680991487622932339732608378404526056060773469792080774849260709925169013007187500718906036166120090833368728823285034500835762757954135962374591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanH0) + ((q11EdgeS002G019082P02AtanDown * q11EdgeS002G019082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G019082P02AtanUp - q11EdgeS002G019082P02AtanDown)) = q11EdgeS002G019082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3c71abadc2a39452 : q11EdgeS002G019082P02AtanShifted.lo = N3.frac (14189537936764346121763495457048770363378876498772396963137716209181325924160541090204553412357127107580684492599328506676010405508114054594564045447751111323201) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_534e6e0f115817f5 : q11EdgeS002G019082P02AtanShifted.hi = N3.frac (14189537936905773680991487622932339732608378404526056060773469792080774849260709925169013007187500718906036166120090833368728823285034500835762757954135962374591) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P02AtanShifted_exact : atanS q11EdgeS002G019082P02AtanReduced = q11EdgeS002G019082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G019082P02AtanReduced q11EdgeS002G019082P02AtanRatio q11EdgeS002G019082P02AtanIndex q11EdgeS002G019082P02AtanSeries q11EdgeS002G019082P02AtanShifted
    q11EdgeS002G019082P02AtanIndex_exact q11EdgeS002G019082P02AtanRatio_exact q11EdgeS002G019082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P02AtanSeries.lo = N3.frac (14189537936764346121763495457048770363378876498772396963137716209181325924160541090204553412357127107580684492599328506676010405508114054594564045447751111323201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f4bbd490e31325d
  have hBridge5 : q11EdgeS002G019082P02AtanSeries.hi = N3.frac (14189537936905773680991487622932339732608378404526056060773469792080774849260709925169013007187500718906036166120090833368728823285034500835762757954135962374591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5149256944ec7421
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14189537936764346121763495457048770363378876498772396963137716209181325924160541090204553412357127107580684492599328506676010405508114054594564045447751111323201 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14189537936764346121763495457048770363378876498772396963137716209181325924160541090204553412357127107580684492599328506676010405508114054594564045447751111323201 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G019082P02AtanSeries.lo) = N3.frac (14189537936764346121763495457048770363378876498772396963137716209181325924160541090204553412357127107580684492599328506676010405508114054594564045447751111323201) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14189537936905773680991487622932339732608378404526056060773469792080774849260709925169013007187500718906036166120090833368728823285034500835762757954135962374591 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14189537936905773680991487622932339732608378404526056060773469792080774849260709925169013007187500718906036166120090833368728823285034500835762757954135962374591 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G019082P02AtanSeries.hi) = N3.frac (14189537936905773680991487622932339732608378404526056060773469792080774849260709925169013007187500718906036166120090833368728823285034500835762757954135962374591) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G019082P02AtanShifted.lo = N3.frac (14189537936764346121763495457048770363378876498772396963137716209181325924160541090204553412357127107580684492599328506676010405508114054594564045447751111323201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c71abadc2a39452
  have hBridge17 : q11EdgeS002G019082P02AtanShifted.hi = N3.frac (14189537936905773680991487622932339732608378404526056060773469792080774849260709925169013007187500718906036166120090833368728823285034500835762757954135962374591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_534e6e0f115817f5
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (14189537936764346121763495457048770363378876498772396963137716209181325924160541090204553412357127107580684492599328506676010405508114054594564045447751111323201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14189537936764346121763495457048770363378876498772396963137716209181325924160541090204553412357127107580684492599328506676010405508114054594564045447751111323201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G019082P02AtanSeries.lo) = q11EdgeS002G019082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (14189537936905773680991487622932339732608378404526056060773469792080774849260709925169013007187500718906036166120090833368728823285034500835762757954135962374591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14189537936905773680991487622932339732608378404526056060773469792080774849260709925169013007187500718906036166120090833368728823285034500835762757954135962374591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G019082P02AtanSeries.hi) = q11EdgeS002G019082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G019082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9434519dae403d2c : q11EdgeS002G019082P02AtanPositive.lo = N3.frac (4361630637850116092823827131202574554274062939042831080682066395142553085353909822000278528117486382976892475678542275044904256344108694379810899545828732954547833098040530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3989ba2a8661ca88 : q11EdgeS002G019082P02AtanPositive.hi = N3.frac (4361630637852813609455927316451617592752111286696987050136173829713568193567632105387691392355667347513464043615530159142291554902219762807219196367041557615854853147344218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G019082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P02AtanPositive_exact : atanP q11EdgeS002G019082P02AtanMagnitude = q11EdgeS002G019082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G019082P02AtanMagnitude q11EdgeS002G019082P02AtanReduced q11EdgeS002G019082P02AtanShifted q11EdgeS002G019082P02AtanPositive
    q11EdgeS002G019082P02AtanReduced_exact q11EdgeS002G019082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P02AtanMagnitude = N3.frac (2378248053668731608221) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (1 : Int) * 218878331675000000000 < (2378248053668731608221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2159369721993731608220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G019082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G019082P02AtanShifted.lo = N3.frac (14189537936764346121763495457048770363378876498772396963137716209181325924160541090204553412357127107580684492599328506676010405508114054594564045447751111323201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c71abadc2a39452
  have hBridge24 : q11EdgeS002G019082P02AtanShifted.hi = N3.frac (14189537936905773680991487622932339732608378404526056060773469792080774849260709925169013007187500718906036166120090833368728823285034500835762757954135962374591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_534e6e0f115817f5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14189537936905773680991487622932339732608378404526056060773469792080774849260709925169013007187500718906036166120090833368728823285034500835762757954135962374591 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4361630637850116092823827131202574554274062939042831080682066395142553085353909822000278528117486382976892475678542275044904256344108694379810899545828732954547833098040530557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082P02AtanShifted.hi) = N3.frac (4361630637850116092823827131202574554274062939042831080682066395142553085353909822000278528117486382976892475678542275044904256344108694379810899545828732954547833098040530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14189537936764346121763495457048770363378876498772396963137716209181325924160541090204553412357127107580684492599328506676010405508114054594564045447751111323201 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4361630637852813609455927316451617592752111286696987050136173829713568193567632105387691392355667347513464043615530159142291554902219762807219196367041557615854853147344218499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082P02AtanShifted.lo) = N3.frac (4361630637852813609455927316451617592752111286696987050136173829713568193567632105387691392355667347513464043615530159142291554902219762807219196367041557615854853147344218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G019082P02AtanPositive.lo = N3.frac (4361630637850116092823827131202574554274062939042831080682066395142553085353909822000278528117486382976892475678542275044904256344108694379810899545828732954547833098040530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9434519dae403d2c
  have hBridge46 : q11EdgeS002G019082P02AtanPositive.hi = N3.frac (4361630637852813609455927316451617592752111286696987050136173829713568193567632105387691392355667347513464043615530159142291554902219762807219196367041557615854853147344218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3989ba2a8661ca88
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4361630637850116092823827131202574554274062939042831080682066395142553085353909822000278528117486382976892475678542275044904256344108694379810899545828732954547833098040530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4361630637850116092823827131202574554274062939042831080682066395142553085353909822000278528117486382976892475678542275044904256344108694379810899545828732954547833098040530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082P02AtanShifted.hi) = q11EdgeS002G019082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4361630637852813609455927316451617592752111286696987050136173829713568193567632105387691392355667347513464043615530159142291554902219762807219196367041557615854853147344218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4361630637852813609455927316451617592752111286696987050136173829713568193567632105387691392355667347513464043615530159142291554902219762807219196367041557615854853147344218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082P02AtanShifted.lo) = q11EdgeS002G019082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G019082P02AtanValue_exact : atanI q11EdgeS002G019082P02AtanArgument = q11EdgeS002G019082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G019082P02AtanArgument q11EdgeS002G019082P02AtanMagnitude q11EdgeS002G019082P02AtanPositive q11EdgeS002G019082P02AtanValue
    q11EdgeS002G019082P02AtanMagnitude_exact q11EdgeS002G019082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P02AtanArgument = N3.frac (2378248053668731608221) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (0 : Int) * 218878331675000000000 ≤ (2378248053668731608221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2378248053668731608221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G019082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082P02AtanPositive.lo = N3.frac (4361630637850116092823827131202574554274062939042831080682066395142553085353909822000278528117486382976892475678542275044904256344108694379810899545828732954547833098040530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9434519dae403d2c
  have hBridge10 : q11EdgeS002G019082P02AtanPositive.hi = N3.frac (4361630637852813609455927316451617592752111286696987050136173829713568193567632105387691392355667347513464043615530159142291554902219762807219196367041557615854853147344218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3989ba2a8661ca88
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1626201257189 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4361630637850116092823827131202574554274062939042831080682066395142553085353909822000278528117486382976892475678542275044904256344108694379810899545828732954547833098040530557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2372295135541491478396227721649587412924693495923689554068099740087367204212322297436894096210663427469673795770012752263018952565561119509405427260822534080112748749737951232 rfl
  have hInt13 : (4361630637850116092823827131202574554274062939042831080682066395142553085353909822000278528117486382976892475678542275044904256344108694379810899545828732954547833098040530557 : Int) * 1099511627776 < ((1626201257189 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 576702463112142732298654876222396663307279323356507514777397453430439732968649009057443929965743627707560017960506115709184873856627031092338243244446304319887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G019082P02AtanPositive.lo) = N3.frac (1626201257189) 1099511627776 := root129_rdn_cert (1626201257189 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1626201257191 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4361630637852813609455927316451617592752111286696987050136173829713568193567632105387691392355667347513464043615530159142291554902219762807219196367041557615854853147344218499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2389248440001165284387800307057543709540901742516491999582840447328135774329232578827406556897790517010558624347827030626813700565589899767141046636111193785878453218101428223 rfl
  have hInt17 : (4361630637852813609455927316451617592752111286696987050136173829713568193567632105387691392355667347513464043615530159142291554902219762807219196367041557615854853147344218499 : Int) * 1099511627776 ≤ (1626201257191 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 559749158652468926307082290814440366691071076763705069262656746189671162851738727666931469278616538166675189382691837345390125856598250834602623869157644614121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G019082P02AtanPositive.hi) = N3.frac (1626201257191) 1099511627776 := root129_rup_cert (1626201257191 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G019082P02AtanValue.lo = N3.frac (1626201257189) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G019082P02AtanValue.hi = N3.frac (1626201257191) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1626201257189 : Int) * 1099511627776 = (1626201257189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G019082P02AtanPositive.lo) = q11EdgeS002G019082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1626201257191 : Int) * 1099511627776 = (1626201257191 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G019082P02AtanPositive.hi) = q11EdgeS002G019082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G019082P02 : EV := ⟨⟨((-14446110225 : Rat) / 34359738368), ((-462275527197 : Rat) / 1099511627776)⟩, ⟨((1410911067099 : Rat) / 2199023255552), ((1410911067101 : Rat) / 2199023255552)⟩, ⟨((1626201257189 : Rat) / 1099511627776), ((1626201257191 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G019082P02AtU_exact : edge q11EdgeS002G019082P02U q11EdgeS002G019082Y = q11EdgeS002G019082P02 := by
  refine q11Edge082_exact q11EdgeS002G019082P02U q11EdgeS002G019082Y q11EdgeS002G019082P02LogArgument q11EdgeS002G019082P02AtanArgument q11EdgeS002G019082P02LogValue q11EdgeS002G019082P02AtanValue q11EdgeS002G019082P02
    q11EdgeS002G019082P02LogArgument_exact q11EdgeS002G019082P02AtanArgument_exact q11EdgeS002G019082P02LogValue_exact q11EdgeS002G019082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P02U = N3.frac (2378248053668731608221) (1257308437913362645000) := rfl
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
  have hInt18 : (0 : Int) * 1257308437913362645000 ≤ (2378248053668731608221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2378248053668731608221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G019082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251461687582672529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251461687582672528 rfl
  have hInt22 : (0 : Int) * 251461687582672529 ≤ (43775666335000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43775666335000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G019082P02LogValue.lo = N3.frac (1410911067099) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G019082P02LogValue.hi = N3.frac (1410911067101) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1410911067099 : Int) * (2199023255552 : Int) = (1410911067099 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P02LogValue.lo) = N3.frac (1410911067099) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1410911067101 : Int) * (2199023255552 : Int) = (1410911067101 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P02LogValue.hi) = N3.frac (1410911067101) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G019082P02AtanValue.lo = N3.frac (1626201257189) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G019082P02AtanValue.hi = N3.frac (1626201257191) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1410911067099 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-788112188453 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P02LogValue.lo) - (1 : Rat)) = N3.frac (-788112188453) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2378248053668731608221 : Int) * (-788112188453 : Int) * (2764850494373242389331485655040000 : Int) = (-1874326278260951863251746516072113 : Int) * 1257308437913362645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1874326278260951863251746516072113) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4320078897458191233330446336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43775666335000000 : Int) * (1626201257189 : Int) * (4320078897458191233330446336 : Int) = (1112313181691612250504921875 : Int) * 251461687582672529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G019082Y * q11EdgeS002G019082P02AtanValue.lo) = N3.frac (1112313181691612250504921875) (4320078897458191233330446336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4320078897458191233330446336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1874326278260951863251746516072113 : Int) * 4320078897458191233330446336 + (1112313181691612250504921875 : Int) * 2764850494373242389331485655040000) * (2764850494373242389331485655040000 : Int) = (-1162445841978320022928596516072113 : Int) * 2764850494373242389331485655040000 * 4320078897458191233330446336 := rfl
  have hBridge57 : ((q11EdgeS002G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P02AtanValue.lo)) = N3.frac (-1162445841978320022928596516072113) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1410911067101 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-788112188451 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P02LogValue.hi) - (1 : Rat)) = N3.frac (-788112188451) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2378248053668731608221 : Int) * (-788112188451 : Int) * (2764850494373242389331485655040000 : Int) = (-1874326278256195367144409052855671 : Int) * 1257308437913362645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1874326278256195367144409052855671) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4320078897458191233330446336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43775666335000000 : Int) * (1626201257191 : Int) * (4320078897458191233330446336 : Int) = (1112313181692980240077890625 : Int) * 251461687582672529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G019082Y * q11EdgeS002G019082P02AtanValue.hi) = N3.frac (1112313181692980240077890625) (4320078897458191233330446336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4320078897458191233330446336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1874326278256195367144409052855671 : Int) * 4320078897458191233330446336 + (1112313181692980240077890625 : Int) * 2764850494373242389331485655040000) * (2764850494373242389331485655040000 : Int) = (-1162445841972688013494559052855671 : Int) * 2764850494373242389331485655040000 * 4320078897458191233330446336 := rfl
  have hBridge77 : ((q11EdgeS002G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P02AtanValue.hi)) = N3.frac (-1162445841972688013494559052855671) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2764850494373242389331485655040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-462275527200 : Int) * 2764850494373242389331485655040000 ≤ (-1162445841978320022928596516072113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545738589525388737281826658189312 rfl
  have hInt80 : (-1162445841978320022928596516072113 : Int) * 1099511627776 < ((-462275527200 : Int)+1) * 2764850494373242389331485655040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2219111904847853652049658996850687 rfl
  have hBridge81 : (rdn ((q11EdgeS002G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P02AtanValue.lo))) = N3.frac (-462275527200) 1099511627776 := root129_rdn_cert (-462275527200 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2764850494373242389331485655040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-462275527197 : Int)-1) * 2764850494373242389331485655040000 < (-1162445841972688013494559052855671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1208497461247223639494723375202303 rfl
  have hInt84 : (-1162445841972688013494559052855671 : Int) * 1099511627776 ≤ (-462275527197 : Int) * 2764850494373242389331485655040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1556353033126018749836762279837696 rfl
  have hBridge85 : (rup ((q11EdgeS002G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P02AtanValue.hi))) = N3.frac (-462275527197) 1099511627776 := root129_rup_cert (-462275527197 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G019082P02.g.lo = N3.frac (-14446110225) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-462275527200 : Int) * 34359738368 = (-14446110225 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P02AtanValue.lo))) = q11EdgeS002G019082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G019082P02.g.hi = N3.frac (-462275527197) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-462275527197 : Int) * 1099511627776 = (-462275527197 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G019082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P02AtanValue.hi))) = q11EdgeS002G019082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G019082P02.l.lo = N3.frac (1410911067099) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1410911067099 : Int) * 2199023255552 = (1410911067099 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P02LogValue.lo) = q11EdgeS002G019082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G019082P02.l.hi = N3.frac (1410911067101) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1410911067101 : Int) * 2199023255552 = (1410911067101 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P02LogValue.hi) = q11EdgeS002G019082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G019082P02.a.lo = N3.frac (1626201257189) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1626201257189 : Int) * 1099511627776 = (1626201257189 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G019082P02AtanValue.lo = q11EdgeS002G019082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G019082P02.a.hi = N3.frac (1626201257191) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1626201257191 : Int) * 1099511627776 = (1626201257191 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G019082P02AtanValue.hi = q11EdgeS002G019082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G019082P02_exact : edge (q11EdgeS002G019082X - pinnedEdge 2) q11EdgeS002G019082Y = q11EdgeS002G019082P02 := by
  rw [q11EdgeS002G019082P02U_exact]
  exact q11EdgeS002G019082P02AtU_exact

end Li2Lean.P0.Q11Data
end
