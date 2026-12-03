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
def q11EdgeS002G019082P00U : Rat := ((2692575163147072269471 : Rat) / 1257308437913362645000)
def q11EdgeS002G019082P00LogArgument : Rat := ((7297868733273314157214570749993350438619841 : Rat) / 1580824508048140089032503051281396025000000)
def q11EdgeS002G019082P00AtanArgument : Rat := ((2692575163147072269471 : Rat) / 218878331675000000000)
theorem q11EdgeS002G019082P00U_exact : q11EdgeS002G019082X - pinnedEdge 0 = q11EdgeS002G019082P00U := by
  have hBridge1 : q11EdgeS002G019082X = N3.frac (3006902272625412930721) (1257308437913362645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006902272625412930721 : Int) * 32 - (8 : Int) * 1257308437913362645000) * (1257308437913362645000 : Int) = (2692575163147072269471 : Int) * 1257308437913362645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G019082X - pinnedEdge 0) = N3.frac (2692575163147072269471) (1257308437913362645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G019082P00U = N3.frac (2692575163147072269471) (1257308437913362645000) := rfl
  have hInt9 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2692575163147072269471 : Int) * 1257308437913362645000 = (2692575163147072269471 : Int) * 1257308437913362645000 := rfl
  have hBridge12 : (q11EdgeS002G019082X - pinnedEdge 0) = q11EdgeS002G019082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G019082P00LogArgument_exact : q11EdgeS002G019082P00U ^ 2 + q11EdgeS002G019082Y ^ 2 = q11EdgeS002G019082P00LogArgument := by
  have hBridge1 : q11EdgeS002G019082P00U = N3.frac (2692575163147072269471) (1257308437913362645000) := rfl
  have hInt2 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2692575163147072269471 : Int) * (2692575163147072269471 : Int) * (1580824508048140089032503051281396025000000 : Int) = (7249961009196482848908945749993350438619841 : Int) * 1257308437913362645000 * 1257308437913362645000 := rfl
  have hBridge6 : (q11EdgeS002G019082P00U * q11EdgeS002G019082P00U) = N3.frac (7249961009196482848908945749993350438619841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P00U ^ 2) = (q11EdgeS002G019082P00U * q11EdgeS002G019082P00U) := pow_two q11EdgeS002G019082P00U
  have hBridge8 : (q11EdgeS002G019082P00U ^ 2) = N3.frac (7249961009196482848908945749993350438619841) (1580824508048140089032503051281396025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7249961009196482848908945749993350438619841 : Int) * 63232980321925603561300122051255841 + (1916308963073252332225000000000000 : Int) * 1580824508048140089032503051281396025000000) * (1580824508048140089032503051281396025000000 : Int) = (7297868733273314157214570749993350438619841 : Int) * 1580824508048140089032503051281396025000000 * 63232980321925603561300122051255841 := rfl
  have hBridge21 : ((q11EdgeS002G019082P00U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = N3.frac (7297868733273314157214570749993350438619841) (1580824508048140089032503051281396025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G019082P00LogArgument = N3.frac (7297868733273314157214570749993350438619841) (1580824508048140089032503051281396025000000) := rfl
  have hInt23 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7297868733273314157214570749993350438619841 : Int) * 1580824508048140089032503051281396025000000 = (7297868733273314157214570749993350438619841 : Int) * 1580824508048140089032503051281396025000000 := rfl
  have hBridge26 : ((q11EdgeS002G019082P00U ^ 2) + (q11EdgeS002G019082Y ^ 2)) = q11EdgeS002G019082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G019082P00AtanArgument_exact : q11EdgeS002G019082P00U / q11EdgeS002G019082Y = q11EdgeS002G019082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G019082P00U = N3.frac (2692575163147072269471) (1257308437913362645000) := rfl
  have hBridge2 : q11EdgeS002G019082Y = N3.frac (43775666335000000) (251461687582672529) := rfl
  have hInt3 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (43775666335000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2692575163147072269471 : Int) * 251461687582672529 * (218878331675000000000 : Int) = (2692575163147072269471 : Int) * 1257308437913362645000 * (43775666335000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G019082P00U / q11EdgeS002G019082Y) = N3.frac (2692575163147072269471) (218878331675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G019082P00AtanArgument = N3.frac (2692575163147072269471) (218878331675000000000) := rfl
  have hInt10 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2692575163147072269471 : Int) * 218878331675000000000 = (2692575163147072269471 : Int) * 218878331675000000000 := rfl
  have hBridge13 : (q11EdgeS002G019082P00U / q11EdgeS002G019082Y) = q11EdgeS002G019082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G019082P00LogK : Int := 2
def q11EdgeS002G019082P00LogDown : Rat := ((1268972534485 : Rat) / 1099511627776)
def q11EdgeS002G019082P00LogUp : Rat := ((634486267243 : Rat) / 549755813888)
def q11EdgeS002G019082P00LogY : Rat := ((169460906709 : Rat) / 2368484162261)
theorem q11EdgeS002G019082P00LogK_exact : logRed q11EdgeS002G019082P00LogArgument = q11EdgeS002G019082P00LogK := by
  have hBridge1 : q11EdgeS002G019082P00LogArgument = N3.frac (7297868733273314157214570749993350438619841) (1580824508048140089032503051281396025000000) := rfl
  have hInt2 : (1580824508048140089032503051281396025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (530268415171187183284149603599718650061761 : Int) * 7297868733273314157214570749993350438619841 + (-2447981586582508626467818356766187465714170 : Int) * 1580824508048140089032503051281396025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G019082P00LogArgument.num = (7297868733273314157214570749993350438619841 : Int) ∧ q11EdgeS002G019082P00LogArgument.den = (1580824508048140089032503051281396025000000 : Nat) := N3.canonical hInt2 (530268415171187183284149603599718650061761) (-2447981586582508626467818356766187465714170) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7297868733273314157214570749993350438619841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7297868733273314157214570749993350438619841 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7297868733273314157214570749993350438619841 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (7297868733273314157214570749993350438619841 : Int) * 1 * (6323298032192560356130012205125584100000000 : Int) = (7297868733273314157214570749993350438619841 : Int) * 1580824508048140089032503051281396025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G019082P00LogArgument / pow2z (2 : Int)) = N3.frac (7297868733273314157214570749993350438619841) (6323298032192560356130012205125584100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (7297868733273314157214570749993350438619841 : Int) * 3 ≤ (4 : Int) * 6323298032192560356130012205125584100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3399585928950298952876336570522285084140477 rfl
  have hBridge42 : (q11EdgeS002G019082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6323298032192560356130012205125584100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6323298032192560356130012205125584099999999 rfl
  have hInt45 : (2 : Int) * 6323298032192560356130012205125584100000000 ≤ (7297868733273314157214570749993350438619841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9247010135434821759383687839728883115859523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G019082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G019082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G019082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7297868733273314157214570749993350438619841 : Int) - (Nat.log2 1580824508048140089032503051281396025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G019082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G019082P00LogDown_exact : rdn (q11EdgeS002G019082P00LogArgument / pow2z q11EdgeS002G019082P00LogK) = q11EdgeS002G019082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G019082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G019082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P00LogArgument = N3.frac (7297868733273314157214570749993350438619841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6323298032192560356130012205125584100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7297868733273314157214570749993350438619841 : Int) * 1 * (6323298032192560356130012205125584100000000 : Int) = (7297868733273314157214570749993350438619841 : Int) * 1580824508048140089032503051281396025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P00LogArgument / pow2z q11EdgeS002G019082P00LogK) = N3.frac (7297868733273314157214570749993350438619841) (6323298032192560356130012205125584100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6323298032192560356130012205125584100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1268972534485 : Int) * 6323298032192560356130012205125584100000000 ≤ (7297868733273314157214570749993350438619841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1510385021582465318109718849887264260303616 rfl
  have hInt18 : (7297868733273314157214570749993350438619841 : Int) * 1099511627776 < ((1268972534485 : Int)+1) * 6323298032192560356130012205125584100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4812913010610095038020293355238319839696383 rfl
  have hBridge19 : (rdn (q11EdgeS002G019082P00LogArgument / pow2z q11EdgeS002G019082P00LogK)) = N3.frac (1268972534485) 1099511627776 := root129_rdn_cert (1268972534485 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082P00LogDown = N3.frac (1268972534485) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1268972534485 : Int) * 1099511627776 = (1268972534485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G019082P00LogArgument / pow2z q11EdgeS002G019082P00LogK)) = q11EdgeS002G019082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082P00LogUp_exact : rup (q11EdgeS002G019082P00LogArgument / pow2z q11EdgeS002G019082P00LogK) = q11EdgeS002G019082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G019082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G019082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G019082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P00LogArgument = N3.frac (7297868733273314157214570749993350438619841) (1580824508048140089032503051281396025000000) := rfl
  have hInt10 : (1580824508048140089032503051281396025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6323298032192560356130012205125584100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7297868733273314157214570749993350438619841 : Int) * 1 * (6323298032192560356130012205125584100000000 : Int) = (7297868733273314157214570749993350438619841 : Int) * 1580824508048140089032503051281396025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P00LogArgument / pow2z q11EdgeS002G019082P00LogK) = N3.frac (7297868733273314157214570749993350438619841) (6323298032192560356130012205125584100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6323298032192560356130012205125584100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1268972534486 : Int)-1) * 6323298032192560356130012205125584100000000 < (7297868733273314157214570749993350438619841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1510385021582465318109718849887264260303615 rfl
  have hInt18 : (7297868733273314157214570749993350438619841 : Int) * 1099511627776 ≤ (1268972534486 : Int) * 6323298032192560356130012205125584100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4812913010610095038020293355238319839696384 rfl
  have hBridge19 : (rup (q11EdgeS002G019082P00LogArgument / pow2z q11EdgeS002G019082P00LogK)) = N3.frac (1268972534486) 1099511627776 := root129_rup_cert (1268972534486 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G019082P00LogUp = N3.frac (634486267243) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1268972534486 : Int) * 549755813888 = (634486267243 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G019082P00LogArgument / pow2z q11EdgeS002G019082P00LogK)) = q11EdgeS002G019082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G019082P00LogY_exact : logCoordinate q11EdgeS002G019082P00LogDown = q11EdgeS002G019082P00LogY := by
  have hBridge1 : q11EdgeS002G019082P00LogDown = N3.frac (1268972534485) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1268972534485 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (169460906709 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G019082P00LogDown - (1 : Rat)) = N3.frac (169460906709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1268972534485 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2368484162261 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G019082P00LogDown + (1 : Rat)) = N3.frac (2368484162261) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169460906709 : Int) * 1099511627776 * (2368484162261 : Int) = (169460906709 : Int) * 1099511627776 * (2368484162261 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G019082P00LogDown - (1 : Rat)) / (q11EdgeS002G019082P00LogDown + (1 : Rat))) = N3.frac (169460906709) (2368484162261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G019082P00LogDown = ((q11EdgeS002G019082P00LogDown - (1 : Rat)) / (q11EdgeS002G019082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G019082P00LogDown = N3.frac (169460906709) (2368484162261) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G019082P00LogY = N3.frac (169460906709) (2368484162261) := rfl
  have hInt23 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169460906709 : Int) * 2368484162261 = (169460906709 : Int) * 2368484162261 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G019082P00LogDown = q11EdgeS002G019082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G019082P00LogH0 : Rat := ((306062599032739256553056286646914878018484957405703034586801970490561713471852791072083366035616464262145840774135895348325236 : Rat) / 305539623783106128499370074960468318086728759350536264385059019503955817504366888708479216603027496518596957222322985676153055)
def q11EdgeS002G019082P00LogH1 : Rat := ((54634042861468609253394565973896145604059894969986144410833396192217405951997239738399040003815224503 : Rat) / 163398409273995940566474236882489866279051117073662257033161599715673878517146050356609686478813535365)
def q11EdgeS002G019082P00LogH2 : Rat := ((1948978458979115487470104031504583607982419343599636931650740518021713797536 : Rat) / 9709248117475362329637037955102947057847237769180391322842817574163660915855)
def q11EdgeS002G019082P00LogH3 : Rat := ((49648889204704114012799552650159174009555124658433 : Rat) / 346158201021243594266738870959836195401077458545051)
def q11EdgeS002G019082P00LogH4 : Rat := ((61965342485816828353849460 : Rat) / 555362005461237906686579979)
def q11EdgeS002G019082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082P00LogP1 : Rat := ((28716998902636401210681 : Rat) / 5609717226881190976632121)
def q11EdgeS002G019082P00LogP2 : Rat := ((824666025974020271341120501845480242548483761 : Rat) / 31468927365567599478794442814530563218279768958641)
def q11EdgeS002G019082P00LogP3 : Rat := ((23681933362937462069966055011880670313841075767547551016341268251241 : Rat) / 176531783954097496902491599183689946506313413985098024051687592257521107561)
def q11EdgeS002G019082P00LogP4 : Rat := ((680074054395783476821322015589264720095732474645592106618955897225211452267534760080705121 : Rat) / 990293389539369336766510526560544644115461315597953072928252119488932597073612426403695069568566881)
def q11EdgeS002G019082P00LogP5 : Rat := ((19529685873795202328877859626455966682212454032778736102002366386055222888022890292223727755169388750272556597401 : Rat) / 5555265886965565972715819544735787601576886533646113897910163990981014863715761612881440301873227209429035585860417921384601)
def q11EdgeS002G019082P00LogP6 : Rat := ((560833967806610451585556227919393345958896173003928641184266164023656852463131091954316317759958283788692901365201569641017090298040081 : Rat) / 31163470746016154478369671888436228250747786056442200299185911377532644650741836744861668216014084243335603188575122972644874872319287063444131368721)
theorem q11EdgeS002G019082P00LogH6_exact : hsum (q11EdgeS002G019082P00LogY ^ 2) 6 0 = q11EdgeS002G019082P00LogH6 := by
  have hBridge1 : q11EdgeS002G019082P00LogY = N3.frac (169460906709) (2368484162261) := rfl
  have hInt2 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169460906709 : Int) * (169460906709 : Int) * (5609717226881190976632121 : Int) = (28716998902636401210681 : Int) * 2368484162261 * 2368484162261 := rfl
  have hBridge6 : (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) = N3.frac (28716998902636401210681) (5609717226881190976632121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P00LogY ^ 2) = (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) := pow_two q11EdgeS002G019082P00LogY
  have hBridge8 : (q11EdgeS002G019082P00LogY ^ 2) = N3.frac (28716998902636401210681) (5609717226881190976632121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G019082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G019082P00LogH5_exact : hsum (q11EdgeS002G019082P00LogY ^ 2) 5 1 = q11EdgeS002G019082P00LogH5 := by
  have hBridge1 : q11EdgeS002G019082P00LogY = N3.frac (169460906709) (2368484162261) := rfl
  have hInt2 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169460906709 : Int) * (169460906709 : Int) * (5609717226881190976632121 : Int) = (28716998902636401210681 : Int) * 2368484162261 * 2368484162261 := rfl
  have hBridge6 : (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) = N3.frac (28716998902636401210681) (5609717226881190976632121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P00LogY ^ 2) = (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) := pow_two q11EdgeS002G019082P00LogY
  have hBridge8 : (q11EdgeS002G019082P00LogY ^ 2) = N3.frac (28716998902636401210681) (5609717226881190976632121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28716998902636401210681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5609717226881190976632121 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G019082P00LogY ^ 2) * q11EdgeS002G019082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082P00LogY ^ 2) * q11EdgeS002G019082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G019082P00LogY ^ 2) * q11EdgeS002G019082P00LogH6)) = q11EdgeS002G019082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P00LogY ^ 2) 5 0 q11EdgeS002G019082P00LogH6 q11EdgeS002G019082P00LogH5 q11EdgeS002G019082P00LogH6_exact hBridge32
theorem q11EdgeS002G019082P00LogH4_exact : hsum (q11EdgeS002G019082P00LogY ^ 2) 4 2 = q11EdgeS002G019082P00LogH4 := by
  have hBridge1 : q11EdgeS002G019082P00LogY = N3.frac (169460906709) (2368484162261) := rfl
  have hInt2 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169460906709 : Int) * (169460906709 : Int) * (5609717226881190976632121 : Int) = (28716998902636401210681 : Int) * 2368484162261 * 2368484162261 := rfl
  have hBridge6 : (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) = N3.frac (28716998902636401210681) (5609717226881190976632121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P00LogY ^ 2) = (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) := pow_two q11EdgeS002G019082P00LogY
  have hBridge8 : (q11EdgeS002G019082P00LogY ^ 2) = N3.frac (28716998902636401210681) (5609717226881190976632121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P00LogH4 = N3.frac (61965342485816828353849460) (555362005461237906686579979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61706889495693100742953331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28716998902636401210681 : Int) * (1 : Int) * (61706889495693100742953331 : Int) = (28716998902636401210681 : Int) * 5609717226881190976632121 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G019082P00LogY ^ 2) * q11EdgeS002G019082P00LogH5) = N3.frac (28716998902636401210681) (61706889495693100742953331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61706889495693100742953331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (555362005461237906686579979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61706889495693100742953331 + (28716998902636401210681 : Int) * 9) * (555362005461237906686579979 : Int) = (61965342485816828353849460 : Int) * 9 * 61706889495693100742953331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082P00LogY ^ 2) * q11EdgeS002G019082P00LogH5)) = N3.frac (61965342485816828353849460) (555362005461237906686579979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (555362005461237906686579979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (555362005461237906686579979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61965342485816828353849460 : Int) * 555362005461237906686579979 = (61965342485816828353849460 : Int) * 555362005461237906686579979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G019082P00LogY ^ 2) * q11EdgeS002G019082P00LogH5)) = q11EdgeS002G019082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P00LogY ^ 2) 4 1 q11EdgeS002G019082P00LogH5 q11EdgeS002G019082P00LogH4 q11EdgeS002G019082P00LogH5_exact hBridge32
theorem q11EdgeS002G019082P00LogH3_exact : hsum (q11EdgeS002G019082P00LogY ^ 2) 3 3 = q11EdgeS002G019082P00LogH3 := by
  have hBridge1 : q11EdgeS002G019082P00LogY = N3.frac (169460906709) (2368484162261) := rfl
  have hInt2 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169460906709 : Int) * (169460906709 : Int) * (5609717226881190976632121 : Int) = (28716998902636401210681 : Int) * 2368484162261 * 2368484162261 := rfl
  have hBridge6 : (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) = N3.frac (28716998902636401210681) (5609717226881190976632121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P00LogY ^ 2) = (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) := pow_two q11EdgeS002G019082P00LogY
  have hBridge8 : (q11EdgeS002G019082P00LogY ^ 2) = N3.frac (28716998902636401210681) (5609717226881190976632121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P00LogH3 = N3.frac (49648889204704114012799552650159174009555124658433) (346158201021243594266738870959836195401077458545051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P00LogH4 = N3.frac (61965342485816828353849460) (555362005461237906686579979) := rfl
  have hInt19 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (555362005461237906686579979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (346158201021243594266738870959836195401077458545051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28716998902636401210681 : Int) * (61965342485816828353849460 : Int) * (346158201021243594266738870959836195401077458545051 : Int) = (197717630240743403265428227325431809401202009140 : Int) * 5609717226881190976632121 * 555362005461237906686579979 := rfl
  have hBridge23 : ((q11EdgeS002G019082P00LogY ^ 2) * q11EdgeS002G019082P00LogH4) = N3.frac (197717630240743403265428227325431809401202009140) (346158201021243594266738870959836195401077458545051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (346158201021243594266738870959836195401077458545051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (346158201021243594266738870959836195401077458545051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 346158201021243594266738870959836195401077458545051 + (197717630240743403265428227325431809401202009140 : Int) * 7) * (346158201021243594266738870959836195401077458545051 : Int) = (49648889204704114012799552650159174009555124658433 : Int) * 7 * 346158201021243594266738870959836195401077458545051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082P00LogY ^ 2) * q11EdgeS002G019082P00LogH4)) = N3.frac (49648889204704114012799552650159174009555124658433) (346158201021243594266738870959836195401077458545051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (346158201021243594266738870959836195401077458545051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (346158201021243594266738870959836195401077458545051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49648889204704114012799552650159174009555124658433 : Int) * 346158201021243594266738870959836195401077458545051 = (49648889204704114012799552650159174009555124658433 : Int) * 346158201021243594266738870959836195401077458545051 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G019082P00LogY ^ 2) * q11EdgeS002G019082P00LogH4)) = q11EdgeS002G019082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P00LogY ^ 2) 3 2 q11EdgeS002G019082P00LogH4 q11EdgeS002G019082P00LogH3 q11EdgeS002G019082P00LogH4_exact hBridge32
theorem q11EdgeS002G019082P00LogH2_exact : hsum (q11EdgeS002G019082P00LogY ^ 2) 2 4 = q11EdgeS002G019082P00LogH2 := by
  have hBridge1 : q11EdgeS002G019082P00LogY = N3.frac (169460906709) (2368484162261) := rfl
  have hInt2 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169460906709 : Int) * (169460906709 : Int) * (5609717226881190976632121 : Int) = (28716998902636401210681 : Int) * 2368484162261 * 2368484162261 := rfl
  have hBridge6 : (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) = N3.frac (28716998902636401210681) (5609717226881190976632121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P00LogY ^ 2) = (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) := pow_two q11EdgeS002G019082P00LogY
  have hBridge8 : (q11EdgeS002G019082P00LogY ^ 2) = N3.frac (28716998902636401210681) (5609717226881190976632121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P00LogH2 = N3.frac (1948978458979115487470104031504583607982419343599636931650740518021713797536) (9709248117475362329637037955102947057847237769180391322842817574163660915855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P00LogH3 = N3.frac (49648889204704114012799552650159174009555124658433) (346158201021243594266738870959836195401077458545051) := rfl
  have hInt19 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (346158201021243594266738870959836195401077458545051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1941849623495072465927407591020589411569447553836078264568563514832732183171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28716998902636401210681 : Int) * (49648889204704114012799552650159174009555124658433 : Int) * (1941849623495072465927407591020589411569447553836078264568563514832732183171 : Int) = (1425767096808604308539288096798839282594357952711733416435400637796322873 : Int) * 5609717226881190976632121 * 346158201021243594266738870959836195401077458545051 := rfl
  have hBridge23 : ((q11EdgeS002G019082P00LogY ^ 2) * q11EdgeS002G019082P00LogH3) = N3.frac (1425767096808604308539288096798839282594357952711733416435400637796322873) (1941849623495072465927407591020589411569447553836078264568563514832732183171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1941849623495072465927407591020589411569447553836078264568563514832732183171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9709248117475362329637037955102947057847237769180391322842817574163660915855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1941849623495072465927407591020589411569447553836078264568563514832732183171 + (1425767096808604308539288096798839282594357952711733416435400637796322873 : Int) * 5) * (9709248117475362329637037955102947057847237769180391322842817574163660915855 : Int) = (1948978458979115487470104031504583607982419343599636931650740518021713797536 : Int) * 5 * 1941849623495072465927407591020589411569447553836078264568563514832732183171 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082P00LogY ^ 2) * q11EdgeS002G019082P00LogH3)) = N3.frac (1948978458979115487470104031504583607982419343599636931650740518021713797536) (9709248117475362329637037955102947057847237769180391322842817574163660915855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9709248117475362329637037955102947057847237769180391322842817574163660915855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9709248117475362329637037955102947057847237769180391322842817574163660915855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1948978458979115487470104031504583607982419343599636931650740518021713797536 : Int) * 9709248117475362329637037955102947057847237769180391322842817574163660915855 = (1948978458979115487470104031504583607982419343599636931650740518021713797536 : Int) * 9709248117475362329637037955102947057847237769180391322842817574163660915855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G019082P00LogY ^ 2) * q11EdgeS002G019082P00LogH3)) = q11EdgeS002G019082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P00LogY ^ 2) 2 3 q11EdgeS002G019082P00LogH3 q11EdgeS002G019082P00LogH2 q11EdgeS002G019082P00LogH3_exact hBridge32
theorem q11EdgeS002G019082P00LogH1_exact : hsum (q11EdgeS002G019082P00LogY ^ 2) 1 5 = q11EdgeS002G019082P00LogH1 := by
  have hBridge1 : q11EdgeS002G019082P00LogY = N3.frac (169460906709) (2368484162261) := rfl
  have hInt2 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169460906709 : Int) * (169460906709 : Int) * (5609717226881190976632121 : Int) = (28716998902636401210681 : Int) * 2368484162261 * 2368484162261 := rfl
  have hBridge6 : (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) = N3.frac (28716998902636401210681) (5609717226881190976632121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P00LogY ^ 2) = (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) := pow_two q11EdgeS002G019082P00LogY
  have hBridge8 : (q11EdgeS002G019082P00LogY ^ 2) = N3.frac (28716998902636401210681) (5609717226881190976632121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P00LogH1 = N3.frac (54634042861468609253394565973896145604059894969986144410833396192217405951997239738399040003815224503) (163398409273995940566474236882489866279051117073662257033161599715673878517146050356609686478813535365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P00LogH2 = N3.frac (1948978458979115487470104031504583607982419343599636931650740518021713797536) (9709248117475362329637037955102947057847237769180391322842817574163660915855) := rfl
  have hInt19 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9709248117475362329637037955102947057847237769180391322842817574163660915855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54466136424665313522158078960829955426350372357887419011053866571891292839048683452203228826271178455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28716998902636401210681 : Int) * (1948978458979115487470104031504583607982419343599636931650740518021713797536 : Int) * (54466136424665313522158078960829955426350372357887419011053866571891292839048683452203228826271178455 : Int) = (55968812267765243745495671022063392569840870699575133259843206775371037649518762065270392514682016 : Int) * 5609717226881190976632121 * 9709248117475362329637037955102947057847237769180391322842817574163660915855 := rfl
  have hBridge23 : ((q11EdgeS002G019082P00LogY ^ 2) * q11EdgeS002G019082P00LogH2) = N3.frac (55968812267765243745495671022063392569840870699575133259843206775371037649518762065270392514682016) (54466136424665313522158078960829955426350372357887419011053866571891292839048683452203228826271178455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54466136424665313522158078960829955426350372357887419011053866571891292839048683452203228826271178455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (163398409273995940566474236882489866279051117073662257033161599715673878517146050356609686478813535365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54466136424665313522158078960829955426350372357887419011053866571891292839048683452203228826271178455 + (55968812267765243745495671022063392569840870699575133259843206775371037649518762065270392514682016 : Int) * 3) * (163398409273995940566474236882489866279051117073662257033161599715673878517146050356609686478813535365 : Int) = (54634042861468609253394565973896145604059894969986144410833396192217405951997239738399040003815224503 : Int) * 3 * 54466136424665313522158078960829955426350372357887419011053866571891292839048683452203228826271178455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082P00LogY ^ 2) * q11EdgeS002G019082P00LogH2)) = N3.frac (54634042861468609253394565973896145604059894969986144410833396192217405951997239738399040003815224503) (163398409273995940566474236882489866279051117073662257033161599715673878517146050356609686478813535365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (163398409273995940566474236882489866279051117073662257033161599715673878517146050356609686478813535365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (163398409273995940566474236882489866279051117073662257033161599715673878517146050356609686478813535365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54634042861468609253394565973896145604059894969986144410833396192217405951997239738399040003815224503 : Int) * 163398409273995940566474236882489866279051117073662257033161599715673878517146050356609686478813535365 = (54634042861468609253394565973896145604059894969986144410833396192217405951997239738399040003815224503 : Int) * 163398409273995940566474236882489866279051117073662257033161599715673878517146050356609686478813535365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G019082P00LogY ^ 2) * q11EdgeS002G019082P00LogH2)) = q11EdgeS002G019082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P00LogY ^ 2) 1 4 q11EdgeS002G019082P00LogH2 q11EdgeS002G019082P00LogH1 q11EdgeS002G019082P00LogH2_exact hBridge32
theorem q11EdgeS002G019082P00LogH0_exact : hsum (q11EdgeS002G019082P00LogY ^ 2) 0 6 = q11EdgeS002G019082P00LogH0 := by
  have hBridge1 : q11EdgeS002G019082P00LogY = N3.frac (169460906709) (2368484162261) := rfl
  have hInt2 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169460906709 : Int) * (169460906709 : Int) * (5609717226881190976632121 : Int) = (28716998902636401210681 : Int) * 2368484162261 * 2368484162261 := rfl
  have hBridge6 : (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) = N3.frac (28716998902636401210681) (5609717226881190976632121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P00LogY ^ 2) = (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) := pow_two q11EdgeS002G019082P00LogY
  have hBridge8 : (q11EdgeS002G019082P00LogY ^ 2) = N3.frac (28716998902636401210681) (5609717226881190976632121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G019082P00LogH0 = N3.frac (306062599032739256553056286646914878018484957405703034586801970490561713471852791072083366035616464262145840774135895348325236) (305539623783106128499370074960468318086728759350536264385059019503955817504366888708479216603027496518596957222322985676153055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G019082P00LogH1 = N3.frac (54634042861468609253394565973896145604059894969986144410833396192217405951997239738399040003815224503) (163398409273995940566474236882489866279051117073662257033161599715673878517146050356609686478813535365) := rfl
  have hInt19 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (163398409273995940566474236882489866279051117073662257033161599715673878517146050356609686478813535365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (305539623783106128499370074960468318086728759350536264385059019503955817504366888708479216603027496518596957222322985676153055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28716998902636401210681 : Int) * (54634042861468609253394565973896145604059894969986144410833396192217405951997239738399040003815224503 : Int) * (305539623783106128499370074960468318086728759350536264385059019503955817504366888708479216603027496518596957222322985676153055 : Int) = (522975249633128053686211686446559931756198055166770201742950986605895967485902363604149432588967743548883551812909672172181 : Int) * 5609717226881190976632121 * 163398409273995940566474236882489866279051117073662257033161599715673878517146050356609686478813535365 := rfl
  have hBridge23 : ((q11EdgeS002G019082P00LogY ^ 2) * q11EdgeS002G019082P00LogH1) = N3.frac (522975249633128053686211686446559931756198055166770201742950986605895967485902363604149432588967743548883551812909672172181) (305539623783106128499370074960468318086728759350536264385059019503955817504366888708479216603027496518596957222322985676153055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (305539623783106128499370074960468318086728759350536264385059019503955817504366888708479216603027496518596957222322985676153055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (305539623783106128499370074960468318086728759350536264385059019503955817504366888708479216603027496518596957222322985676153055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 305539623783106128499370074960468318086728759350536264385059019503955817504366888708479216603027496518596957222322985676153055 + (522975249633128053686211686446559931756198055166770201742950986605895967485902363604149432588967743548883551812909672172181 : Int) * 1) * (305539623783106128499370074960468318086728759350536264385059019503955817504366888708479216603027496518596957222322985676153055 : Int) = (306062599032739256553056286646914878018484957405703034586801970490561713471852791072083366035616464262145840774135895348325236 : Int) * 1 * 305539623783106128499370074960468318086728759350536264385059019503955817504366888708479216603027496518596957222322985676153055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082P00LogY ^ 2) * q11EdgeS002G019082P00LogH1)) = N3.frac (306062599032739256553056286646914878018484957405703034586801970490561713471852791072083366035616464262145840774135895348325236) (305539623783106128499370074960468318086728759350536264385059019503955817504366888708479216603027496518596957222322985676153055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (305539623783106128499370074960468318086728759350536264385059019503955817504366888708479216603027496518596957222322985676153055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305539623783106128499370074960468318086728759350536264385059019503955817504366888708479216603027496518596957222322985676153055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306062599032739256553056286646914878018484957405703034586801970490561713471852791072083366035616464262145840774135895348325236 : Int) * 305539623783106128499370074960468318086728759350536264385059019503955817504366888708479216603027496518596957222322985676153055 = (306062599032739256553056286646914878018484957405703034586801970490561713471852791072083366035616464262145840774135895348325236 : Int) * 305539623783106128499370074960468318086728759350536264385059019503955817504366888708479216603027496518596957222322985676153055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G019082P00LogY ^ 2) * q11EdgeS002G019082P00LogH1)) = q11EdgeS002G019082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G019082P00LogY ^ 2) 0 5 q11EdgeS002G019082P00LogH1 q11EdgeS002G019082P00LogH0 q11EdgeS002G019082P00LogH1_exact hBridge32
theorem q11EdgeS002G019082P00LogP0_exact : (q11EdgeS002G019082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G019082P00LogP0 := by
  have hBridge1 : q11EdgeS002G019082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G019082P00LogP1_exact : (q11EdgeS002G019082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G019082P00LogP1 := by
  have hBridge1 : q11EdgeS002G019082P00LogP1 = N3.frac (28716998902636401210681) (5609717226881190976632121) := rfl
  have hBridge2 : q11EdgeS002G019082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082P00LogY = N3.frac (169460906709) (2368484162261) := rfl
  have hInt4 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169460906709 : Int) * (169460906709 : Int) * (5609717226881190976632121 : Int) = (28716998902636401210681 : Int) * 2368484162261 * 2368484162261 := rfl
  have hBridge8 : (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) = N3.frac (28716998902636401210681) (5609717226881190976632121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P00LogY ^ 2) = (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) := pow_two q11EdgeS002G019082P00LogY
  have hBridge10 : (q11EdgeS002G019082P00LogY ^ 2) = N3.frac (28716998902636401210681) (5609717226881190976632121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28716998902636401210681 : Int) * (5609717226881190976632121 : Int) = (28716998902636401210681 : Int) * 1 * 5609717226881190976632121 := rfl
  have hBridge15 : (q11EdgeS002G019082P00LogP0 * (q11EdgeS002G019082P00LogY ^ 2)) = N3.frac (28716998902636401210681) (5609717226881190976632121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28716998902636401210681 : Int) * 5609717226881190976632121 = (28716998902636401210681 : Int) * 5609717226881190976632121 := rfl
  have hBridge19 : (q11EdgeS002G019082P00LogP0 * (q11EdgeS002G019082P00LogY ^ 2)) = q11EdgeS002G019082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P00LogY ^ 2) 0 q11EdgeS002G019082P00LogP0 q11EdgeS002G019082P00LogP1 q11EdgeS002G019082P00LogP0_exact hBridge19
theorem q11EdgeS002G019082P00LogP2_exact : (q11EdgeS002G019082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G019082P00LogP2 := by
  have hBridge1 : q11EdgeS002G019082P00LogP2 = N3.frac (824666025974020271341120501845480242548483761) (31468927365567599478794442814530563218279768958641) := rfl
  have hBridge2 : q11EdgeS002G019082P00LogP1 = N3.frac (28716998902636401210681) (5609717226881190976632121) := rfl
  have hBridge3 : q11EdgeS002G019082P00LogY = N3.frac (169460906709) (2368484162261) := rfl
  have hInt4 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169460906709 : Int) * (169460906709 : Int) * (5609717226881190976632121 : Int) = (28716998902636401210681 : Int) * 2368484162261 * 2368484162261 := rfl
  have hBridge8 : (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) = N3.frac (28716998902636401210681) (5609717226881190976632121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P00LogY ^ 2) = (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) := pow_two q11EdgeS002G019082P00LogY
  have hBridge10 : (q11EdgeS002G019082P00LogY ^ 2) = N3.frac (28716998902636401210681) (5609717226881190976632121) := hBridge9.trans hBridge8
  have hInt11 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31468927365567599478794442814530563218279768958641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28716998902636401210681 : Int) * (28716998902636401210681 : Int) * (31468927365567599478794442814530563218279768958641 : Int) = (824666025974020271341120501845480242548483761 : Int) * 5609717226881190976632121 * 5609717226881190976632121 := rfl
  have hBridge15 : (q11EdgeS002G019082P00LogP1 * (q11EdgeS002G019082P00LogY ^ 2)) = N3.frac (824666025974020271341120501845480242548483761) (31468927365567599478794442814530563218279768958641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31468927365567599478794442814530563218279768958641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31468927365567599478794442814530563218279768958641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (824666025974020271341120501845480242548483761 : Int) * 31468927365567599478794442814530563218279768958641 = (824666025974020271341120501845480242548483761 : Int) * 31468927365567599478794442814530563218279768958641 := rfl
  have hBridge19 : (q11EdgeS002G019082P00LogP1 * (q11EdgeS002G019082P00LogY ^ 2)) = q11EdgeS002G019082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P00LogY ^ 2) 1 q11EdgeS002G019082P00LogP1 q11EdgeS002G019082P00LogP2 q11EdgeS002G019082P00LogP1_exact hBridge19
theorem q11EdgeS002G019082P00LogP3_exact : (q11EdgeS002G019082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G019082P00LogP3 := by
  have hBridge1 : q11EdgeS002G019082P00LogP3 = N3.frac (23681933362937462069966055011880670313841075767547551016341268251241) (176531783954097496902491599183689946506313413985098024051687592257521107561) := rfl
  have hBridge2 : q11EdgeS002G019082P00LogP2 = N3.frac (824666025974020271341120501845480242548483761) (31468927365567599478794442814530563218279768958641) := rfl
  have hBridge3 : q11EdgeS002G019082P00LogY = N3.frac (169460906709) (2368484162261) := rfl
  have hInt4 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169460906709 : Int) * (169460906709 : Int) * (5609717226881190976632121 : Int) = (28716998902636401210681 : Int) * 2368484162261 * 2368484162261 := rfl
  have hBridge8 : (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) = N3.frac (28716998902636401210681) (5609717226881190976632121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P00LogY ^ 2) = (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) := pow_two q11EdgeS002G019082P00LogY
  have hBridge10 : (q11EdgeS002G019082P00LogY ^ 2) = N3.frac (28716998902636401210681) (5609717226881190976632121) := hBridge9.trans hBridge8
  have hInt11 : (31468927365567599478794442814530563218279768958641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (176531783954097496902491599183689946506313413985098024051687592257521107561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (824666025974020271341120501845480242548483761 : Int) * (28716998902636401210681 : Int) * (176531783954097496902491599183689946506313413985098024051687592257521107561 : Int) = (23681933362937462069966055011880670313841075767547551016341268251241 : Int) * 31468927365567599478794442814530563218279768958641 * 5609717226881190976632121 := rfl
  have hBridge15 : (q11EdgeS002G019082P00LogP2 * (q11EdgeS002G019082P00LogY ^ 2)) = N3.frac (23681933362937462069966055011880670313841075767547551016341268251241) (176531783954097496902491599183689946506313413985098024051687592257521107561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (176531783954097496902491599183689946506313413985098024051687592257521107561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (176531783954097496902491599183689946506313413985098024051687592257521107561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23681933362937462069966055011880670313841075767547551016341268251241 : Int) * 176531783954097496902491599183689946506313413985098024051687592257521107561 = (23681933362937462069966055011880670313841075767547551016341268251241 : Int) * 176531783954097496902491599183689946506313413985098024051687592257521107561 := rfl
  have hBridge19 : (q11EdgeS002G019082P00LogP2 * (q11EdgeS002G019082P00LogY ^ 2)) = q11EdgeS002G019082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P00LogY ^ 2) 2 q11EdgeS002G019082P00LogP2 q11EdgeS002G019082P00LogP3 q11EdgeS002G019082P00LogP2_exact hBridge19
theorem q11EdgeS002G019082P00LogP4_exact : (q11EdgeS002G019082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G019082P00LogP4 := by
  have hBridge1 : q11EdgeS002G019082P00LogP4 = N3.frac (680074054395783476821322015589264720095732474645592106618955897225211452267534760080705121) (990293389539369336766510526560544644115461315597953072928252119488932597073612426403695069568566881) := rfl
  have hBridge2 : q11EdgeS002G019082P00LogP3 = N3.frac (23681933362937462069966055011880670313841075767547551016341268251241) (176531783954097496902491599183689946506313413985098024051687592257521107561) := rfl
  have hBridge3 : q11EdgeS002G019082P00LogY = N3.frac (169460906709) (2368484162261) := rfl
  have hInt4 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169460906709 : Int) * (169460906709 : Int) * (5609717226881190976632121 : Int) = (28716998902636401210681 : Int) * 2368484162261 * 2368484162261 := rfl
  have hBridge8 : (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) = N3.frac (28716998902636401210681) (5609717226881190976632121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P00LogY ^ 2) = (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) := pow_two q11EdgeS002G019082P00LogY
  have hBridge10 : (q11EdgeS002G019082P00LogY ^ 2) = N3.frac (28716998902636401210681) (5609717226881190976632121) := hBridge9.trans hBridge8
  have hInt11 : (176531783954097496902491599183689946506313413985098024051687592257521107561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (990293389539369336766510526560544644115461315597953072928252119488932597073612426403695069568566881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23681933362937462069966055011880670313841075767547551016341268251241 : Int) * (28716998902636401210681 : Int) * (990293389539369336766510526560544644115461315597953072928252119488932597073612426403695069568566881 : Int) = (680074054395783476821322015589264720095732474645592106618955897225211452267534760080705121 : Int) * 176531783954097496902491599183689946506313413985098024051687592257521107561 * 5609717226881190976632121 := rfl
  have hBridge15 : (q11EdgeS002G019082P00LogP3 * (q11EdgeS002G019082P00LogY ^ 2)) = N3.frac (680074054395783476821322015589264720095732474645592106618955897225211452267534760080705121) (990293389539369336766510526560544644115461315597953072928252119488932597073612426403695069568566881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (990293389539369336766510526560544644115461315597953072928252119488932597073612426403695069568566881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (990293389539369336766510526560544644115461315597953072928252119488932597073612426403695069568566881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (680074054395783476821322015589264720095732474645592106618955897225211452267534760080705121 : Int) * 990293389539369336766510526560544644115461315597953072928252119488932597073612426403695069568566881 = (680074054395783476821322015589264720095732474645592106618955897225211452267534760080705121 : Int) * 990293389539369336766510526560544644115461315597953072928252119488932597073612426403695069568566881 := rfl
  have hBridge19 : (q11EdgeS002G019082P00LogP3 * (q11EdgeS002G019082P00LogY ^ 2)) = q11EdgeS002G019082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P00LogY ^ 2) 3 q11EdgeS002G019082P00LogP3 q11EdgeS002G019082P00LogP4 q11EdgeS002G019082P00LogP3_exact hBridge19
theorem q11EdgeS002G019082P00LogP5_exact : (q11EdgeS002G019082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G019082P00LogP5 := by
  have hBridge1 : q11EdgeS002G019082P00LogP5 = N3.frac (19529685873795202328877859626455966682212454032778736102002366386055222888022890292223727755169388750272556597401) (5555265886965565972715819544735787601576886533646113897910163990981014863715761612881440301873227209429035585860417921384601) := rfl
  have hBridge2 : q11EdgeS002G019082P00LogP4 = N3.frac (680074054395783476821322015589264720095732474645592106618955897225211452267534760080705121) (990293389539369336766510526560544644115461315597953072928252119488932597073612426403695069568566881) := rfl
  have hBridge3 : q11EdgeS002G019082P00LogY = N3.frac (169460906709) (2368484162261) := rfl
  have hInt4 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169460906709 : Int) * (169460906709 : Int) * (5609717226881190976632121 : Int) = (28716998902636401210681 : Int) * 2368484162261 * 2368484162261 := rfl
  have hBridge8 : (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) = N3.frac (28716998902636401210681) (5609717226881190976632121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P00LogY ^ 2) = (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) := pow_two q11EdgeS002G019082P00LogY
  have hBridge10 : (q11EdgeS002G019082P00LogY ^ 2) = N3.frac (28716998902636401210681) (5609717226881190976632121) := hBridge9.trans hBridge8
  have hInt11 : (990293389539369336766510526560544644115461315597953072928252119488932597073612426403695069568566881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5555265886965565972715819544735787601576886533646113897910163990981014863715761612881440301873227209429035585860417921384601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (680074054395783476821322015589264720095732474645592106618955897225211452267534760080705121 : Int) * (28716998902636401210681 : Int) * (5555265886965565972715819544735787601576886533646113897910163990981014863715761612881440301873227209429035585860417921384601 : Int) = (19529685873795202328877859626455966682212454032778736102002366386055222888022890292223727755169388750272556597401 : Int) * 990293389539369336766510526560544644115461315597953072928252119488932597073612426403695069568566881 * 5609717226881190976632121 := rfl
  have hBridge15 : (q11EdgeS002G019082P00LogP4 * (q11EdgeS002G019082P00LogY ^ 2)) = N3.frac (19529685873795202328877859626455966682212454032778736102002366386055222888022890292223727755169388750272556597401) (5555265886965565972715819544735787601576886533646113897910163990981014863715761612881440301873227209429035585860417921384601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5555265886965565972715819544735787601576886533646113897910163990981014863715761612881440301873227209429035585860417921384601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5555265886965565972715819544735787601576886533646113897910163990981014863715761612881440301873227209429035585860417921384601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19529685873795202328877859626455966682212454032778736102002366386055222888022890292223727755169388750272556597401 : Int) * 5555265886965565972715819544735787601576886533646113897910163990981014863715761612881440301873227209429035585860417921384601 = (19529685873795202328877859626455966682212454032778736102002366386055222888022890292223727755169388750272556597401 : Int) * 5555265886965565972715819544735787601576886533646113897910163990981014863715761612881440301873227209429035585860417921384601 := rfl
  have hBridge19 : (q11EdgeS002G019082P00LogP4 * (q11EdgeS002G019082P00LogY ^ 2)) = q11EdgeS002G019082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P00LogY ^ 2) 4 q11EdgeS002G019082P00LogP4 q11EdgeS002G019082P00LogP5 q11EdgeS002G019082P00LogP4_exact hBridge19
theorem q11EdgeS002G019082P00LogP6_exact : (q11EdgeS002G019082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G019082P00LogP6 := by
  have hBridge1 : q11EdgeS002G019082P00LogP6 = N3.frac (560833967806610451585556227919393345958896173003928641184266164023656852463131091954316317759958283788692901365201569641017090298040081) (31163470746016154478369671888436228250747786056442200299185911377532644650741836744861668216014084243335603188575122972644874872319287063444131368721) := rfl
  have hBridge2 : q11EdgeS002G019082P00LogP5 = N3.frac (19529685873795202328877859626455966682212454032778736102002366386055222888022890292223727755169388750272556597401) (5555265886965565972715819544735787601576886533646113897910163990981014863715761612881440301873227209429035585860417921384601) := rfl
  have hBridge3 : q11EdgeS002G019082P00LogY = N3.frac (169460906709) (2368484162261) := rfl
  have hInt4 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169460906709 : Int) * (169460906709 : Int) * (5609717226881190976632121 : Int) = (28716998902636401210681 : Int) * 2368484162261 * 2368484162261 := rfl
  have hBridge8 : (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) = N3.frac (28716998902636401210681) (5609717226881190976632121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P00LogY ^ 2) = (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) := pow_two q11EdgeS002G019082P00LogY
  have hBridge10 : (q11EdgeS002G019082P00LogY ^ 2) = N3.frac (28716998902636401210681) (5609717226881190976632121) := hBridge9.trans hBridge8
  have hInt11 : (5555265886965565972715819544735787601576886533646113897910163990981014863715761612881440301873227209429035585860417921384601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31163470746016154478369671888436228250747786056442200299185911377532644650741836744861668216014084243335603188575122972644874872319287063444131368721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19529685873795202328877859626455966682212454032778736102002366386055222888022890292223727755169388750272556597401 : Int) * (28716998902636401210681 : Int) * (31163470746016154478369671888436228250747786056442200299185911377532644650741836744861668216014084243335603188575122972644874872319287063444131368721 : Int) = (560833967806610451585556227919393345958896173003928641184266164023656852463131091954316317759958283788692901365201569641017090298040081 : Int) * 5555265886965565972715819544735787601576886533646113897910163990981014863715761612881440301873227209429035585860417921384601 * 5609717226881190976632121 := rfl
  have hBridge15 : (q11EdgeS002G019082P00LogP5 * (q11EdgeS002G019082P00LogY ^ 2)) = N3.frac (560833967806610451585556227919393345958896173003928641184266164023656852463131091954316317759958283788692901365201569641017090298040081) (31163470746016154478369671888436228250747786056442200299185911377532644650741836744861668216014084243335603188575122972644874872319287063444131368721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31163470746016154478369671888436228250747786056442200299185911377532644650741836744861668216014084243335603188575122972644874872319287063444131368721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31163470746016154478369671888436228250747786056442200299185911377532644650741836744861668216014084243335603188575122972644874872319287063444131368721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (560833967806610451585556227919393345958896173003928641184266164023656852463131091954316317759958283788692901365201569641017090298040081 : Int) * 31163470746016154478369671888436228250747786056442200299185911377532644650741836744861668216014084243335603188575122972644874872319287063444131368721 = (560833967806610451585556227919393345958896173003928641184266164023656852463131091954316317759958283788692901365201569641017090298040081 : Int) * 31163470746016154478369671888436228250747786056442200299185911377532644650741836744861668216014084243335603188575122972644874872319287063444131368721 := rfl
  have hBridge19 : (q11EdgeS002G019082P00LogP5 * (q11EdgeS002G019082P00LogY ^ 2)) = q11EdgeS002G019082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P00LogY ^ 2) 5 q11EdgeS002G019082P00LogP5 q11EdgeS002G019082P00LogP6 q11EdgeS002G019082P00LogP5_exact hBridge19
def q11EdgeS002G019082P00LogPositive : QI := ⟨((1681852348051 : Rat) / 1099511627776), ((420463087013 : Rat) / 274877906944)⟩
theorem q11EdgeS002G019082P00LogPositive_exact : logPos q11EdgeS002G019082P00LogArgument q11EdgeS002G019082P00LogK = q11EdgeS002G019082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G019082P00LogArgument q11EdgeS002G019082P00LogK q11EdgeS002G019082P00LogDown q11EdgeS002G019082P00LogUp q11EdgeS002G019082P00LogY q11EdgeS002G019082P00LogH0 q11EdgeS002G019082P00LogP6 q11EdgeS002G019082P00LogPositive
    q11EdgeS002G019082P00LogDown_exact q11EdgeS002G019082P00LogUp_exact q11EdgeS002G019082P00LogY_exact q11EdgeS002G019082P00LogH0_exact q11EdgeS002G019082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P00LogDown = N3.frac (1268972534485) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G019082P00LogUp = N3.frac (634486267243) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G019082P00LogY = N3.frac (169460906709) (2368484162261) := rfl
  have hBridge7 : q11EdgeS002G019082P00LogH0 = N3.frac (306062599032739256553056286646914878018484957405703034586801970490561713471852791072083366035616464262145840774135895348325236) (305539623783106128499370074960468318086728759350536264385059019503955817504366888708479216603027496518596957222322985676153055) := rfl
  have hBridge8 : q11EdgeS002G019082P00LogP6 = N3.frac (560833967806610451585556227919393345958896173003928641184266164023656852463131091954316317759958283788692901365201569641017090298040081) (31163470746016154478369671888436228250747786056442200299185911377532644650741836744861668216014084243335603188575122972644874872319287063444131368721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1268972534485 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1268972534484 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G019082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2368484162261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2368484162260 rfl
  have hInt15 : (0 : Int) * 2368484162261 ≤ (169460906709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169460906709 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G019082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (305539623783106128499370074960468318086728759350536264385059019503955817504366888708479216603027496518596957222322985676153055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (723665759873471230323285549058957577055877439932290754593146922134868854197387810111889417583351142288197208233817310257547671116890857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (169460906709 : Int) * (306062599032739256553056286646914878018484957405703034586801970490561713471852791072083366035616464262145840774135895348325236 : Int) * (723665759873471230323285549058957577055877439932290754593146922134868854197387810111889417583351142288197208233817310257547671116890857355 : Int) = (51865645541801100791459488300298804566554594144447680608672249083958449491660834325247587386032300821631928843578211301710729877186408324 : Int) * 2368484162261 * 305539623783106128499370074960468318086728759350536264385059019503955817504366888708479216603027496518596957222322985676153055 := rfl
  have hBridge21 : (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogH0) = N3.frac (51865645541801100791459488300298804566554594144447680608672249083958449491660834325247587386032300821631928843578211301710729877186408324) (723665759873471230323285549058957577055877439932290754593146922134868854197387810111889417583351142288197208233817310257547671116890857355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (723665759873471230323285549058957577055877439932290754593146922134868854197387810111889417583351142288197208233817310257547671116890857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (723665759873471230323285549058957577055877439932290754593146922134868854197387810111889417583351142288197208233817310257547671116890857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (51865645541801100791459488300298804566554594144447680608672249083958449491660834325247587386032300821631928843578211301710729877186408324 : Int) * (723665759873471230323285549058957577055877439932290754593146922134868854197387810111889417583351142288197208233817310257547671116890857355 : Int) = (103731291083602201582918976600597609133109188288895361217344498167916898983321668650495174772064601643263857687156422603421459754372816648 : Int) * 1 * 723665759873471230323285549058957577055877439932290754593146922134868854197387810111889417583351142288197208233817310257547671116890857355 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogH0)) = N3.frac (103731291083602201582918976600597609133109188288895361217344498167916898983321668650495174772064601643263857687156422603421459754372816648) (723665759873471230323285549058957577055877439932290754593146922134868854197387810111889417583351142288197208233817310257547671116890857355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31163470746016154478369671888436228250747786056442200299185911377532644650741836744861668216014084243335603188575122972644874872319287063444131368721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (73810186903023252342874155767752321921794951504692961637784906869309194362792082134838115440937048703653806190367470540129852481420315958574248242221988984038181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (169460906709 : Int) * (560833967806610451585556227919393345958896173003928641184266164023656852463131091954316317759958283788692901365201569641017090298040081 : Int) * (73810186903023252342874155767752321921794951504692961637784906869309194362792082134838115440937048703653806190367470540129852481420315958574248242221988984038181 : Int) = (95039432697714323089644305071322256971415866522035875754220063700238205944283234835707698013796690584847434827298961931916763758870799171883803429 : Int) * 2368484162261 * 31163470746016154478369671888436228250747786056442200299185911377532644650741836744861668216014084243335603188575122972644874872319287063444131368721 := rfl
  have hBridge31 : (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogP6) = N3.frac (95039432697714323089644305071322256971415866522035875754220063700238205944283234835707698013796690584847434827298961931916763758870799171883803429) (73810186903023252342874155767752321921794951504692961637784906869309194362792082134838115440937048703653806190367470540129852481420315958574248242221988984038181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2368484162261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (169460906709 : Int) * (169460906709 : Int) * (5609717226881190976632121 : Int) = (28716998902636401210681 : Int) * 2368484162261 * 2368484162261 := rfl
  have hBridge36 : (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) = N3.frac (28716998902636401210681) (5609717226881190976632121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G019082P00LogY ^ 2) = (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogY) := pow_two q11EdgeS002G019082P00LogY
  have hBridge38 : (q11EdgeS002G019082P00LogY ^ 2) = N3.frac (28716998902636401210681) (5609717226881190976632121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5609717226881190976632121 - (28716998902636401210681 : Int) * 1) * (5609717226881190976632121 : Int) = (5581000227978554575421440 : Int) * 1 * 5609717226881190976632121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G019082P00LogY ^ 2)) = N3.frac (5581000227978554575421440) (5609717226881190976632121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (73810186903023252342874155767752321921794951504692961637784906869309194362792082134838115440937048703653806190367470540129852481420315958574248242221988984038181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5609717226881190976632121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (73432341287893033965677169528884861678230860500011719032251164754571730905615123531015793808704514303544841797047627811804916564935761591262716697107456946339840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5581000227978554575421440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (95039432697714323089644305071322256971415866522035875754220063700238205944283234835707698013796690584847434827298961931916763758870799171883803429 : Int) * 5609717226881190976632121 * (73432341287893033965677169528884861678230860500011719032251164754571730905615123531015793808704514303544841797047627811804916564935761591262716697107456946339840 : Int) = (95039432697714323089644305071322256971415866522035875754220063700238205944283234835707698013796690584847434827298961931916763758870799171883803429 : Int) * 73810186903023252342874155767752321921794951504692961637784906869309194362792082134838115440937048703653806190367470540129852481420315958574248242221988984038181 * (5581000227978554575421440 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogP6) / ((1 : Rat) - (q11EdgeS002G019082P00LogY ^ 2))) = N3.frac (95039432697714323089644305071322256971415866522035875754220063700238205944283234835707698013796690584847434827298961931916763758870799171883803429) (73432341287893033965677169528884861678230860500011719032251164754571730905615123531015793808704514303544841797047627811804916564935761591262716697107456946339840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (73432341287893033965677169528884861678230860500011719032251164754571730905615123531015793808704514303544841797047627811804916564935761591262716697107456946339840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36716170643946516982838584764442430839115430250005859516125582377285865452807561765507896904352257151772420898523813905902458282467880795631358348553728473169920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (95039432697714323089644305071322256971415866522035875754220063700238205944283234835707698013796690584847434827298961931916763758870799171883803429 : Int) * (36716170643946516982838584764442430839115430250005859516125582377285865452807561765507896904352257151772420898523813905902458282467880795631358348553728473169920 : Int) = (95039432697714323089644305071322256971415866522035875754220063700238205944283234835707698013796690584847434827298961931916763758870799171883803429 : Int) * 1 * 73432341287893033965677169528884861678230860500011719032251164754571730905615123531015793808704514303544841797047627811804916564935761591262716697107456946339840 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogP6) / ((1 : Rat) - (q11EdgeS002G019082P00LogY ^ 2)))) = N3.frac (95039432697714323089644305071322256971415866522035875754220063700238205944283234835707698013796690584847434827298961931916763758870799171883803429) (36716170643946516982838584764442430839115430250005859516125582377285865452807561765507896904352257151772420898523813905902458282467880795631358348553728473169920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G019082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G019082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G019082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G019082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((634486267243 : Int) * 1099511627776 - (1268972534485 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G019082P00LogUp - q11EdgeS002G019082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1268972534485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1268972534485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1268972534485 : Int) = (1 : Int) * 1099511627776 * (1268972534485 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G019082P00LogUp - q11EdgeS002G019082P00LogDown) / q11EdgeS002G019082P00LogDown) = N3.frac (1) (1268972534485) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (723665759873471230323285549058957577055877439932290754593146922134868854197387810111889417583351142288197208233817310257547671116890857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (36716170643946516982838584764442430839115430250005859516125582377285865452807561765507896904352257151772420898523813905902458282467880795631358348553728473169920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (403877877083411686811224432408866739230269732750064454677381406150144519980883179420586865947874828669496629883761952964927041107146688751944941834091013204869120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((103731291083602201582918976600597609133109188288895361217344498167916898983321668650495174772064601643263857687156422603421459754372816648 : Int) * 36716170643946516982838584764442430839115430250005859516125582377285865452807561765507896904352257151772420898523813905902458282467880795631358348553728473169920 - (95039432697714323089644305071322256971415866522035875754220063700238205944283234835707698013796690584847434827298961931916763758870799171883803429 : Int) * 723665759873471230323285549058957577055877439932290754593146922134868854197387810111889417583351142288197208233817310257547671116890857355) * (403877877083411686811224432408866739230269732750064454677381406150144519980883179420586865947874828669496629883761952964927041107146688751944941834091013204869120 : Int) = (57892435918608323817860597630831400227591991925766553335562173039399442220077914077760764837157250050763172972645862790482505124290022594890973929351053722975593 : Int) * 723665759873471230323285549058957577055877439932290754593146922134868854197387810111889417583351142288197208233817310257547671116890857355 * 36716170643946516982838584764442430839115430250005859516125582377285865452807561765507896904352257151772420898523813905902458282467880795631358348553728473169920 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogP6) / ((1 : Rat) - (q11EdgeS002G019082P00LogY ^ 2))))) = N3.frac (57892435918608323817860597630831400227591991925766553335562173039399442220077914077760764837157250050763172972645862790482505124290022594890973929351053722975593) (403877877083411686811224432408866739230269732750064454677381406150144519980883179420586865947874828669496629883761952964927041107146688751944941834091013204869120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G019082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (403877877083411686811224432408866739230269732750064454677381406150144519980883179420586865947874828669496629883761952964927041107146688751944941834091013204869120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (38516795833913010293123667946707414553667996668821759670007839789404346464241331045206724734103663317632353771568484589092926130976361155695432837876416512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((57892435918608323817860597630831400227591991925766553335562173039399442220077914077760764837157250050763172972645862790482505124290022594890973929351053722975593 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 403877877083411686811224432408866739230269732750064454677381406150144519980883179420586865947874828669496629883761952964927041107146688751944941834091013204869120) * (38516795833913010293123667946707414553667996668821759670007839789404346464241331045206724734103663317632353771568484589092926130976361155695432837876416512000000000000000000000 : Int) = (58916669797936843920006896395917367988751587068664042694616424060464240284978295662623743690677133358676032913719827601256348706860750014069628485766323956227063973430838052633 : Int) * 403877877083411686811224432408866739230269732750064454677381406150144519980883179420586865947874828669496629883761952964927041107146688751944941834091013204869120 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogP6) / ((1 : Rat) - (q11EdgeS002G019082P00LogY ^ 2))))) + ((q11EdgeS002G019082P00LogK : Rat) * L2.lo)) = N3.frac (58916669797936843920006896395917367988751587068664042694616424060464240284978295662623743690677133358676032913719827601256348706860750014069628485766323956227063973430838052633) (38516795833913010293123667946707414553667996668821759670007839789404346464241331045206724734103663317632353771568484589092926130976361155695432837876416512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (723665759873471230323285549058957577055877439932290754593146922134868854197387810111889417583351142288197208233817310257547671116890857355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (36716170643946516982838584764442430839115430250005859516125582377285865452807561765507896904352257151772420898523813905902458282467880795631358348553728473169920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (403877877083411686811224432408866739230269732750064454677381406150144519980883179420586865947874828669496629883761952964927041107146688751944941834091013204869120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((103731291083602201582918976600597609133109188288895361217344498167916898983321668650495174772064601643263857687156422603421459754372816648 : Int) * 36716170643946516982838584764442430839115430250005859516125582377285865452807561765507896904352257151772420898523813905902458282467880795631358348553728473169920 + (95039432697714323089644305071322256971415866522035875754220063700238205944283234835707698013796690584847434827298961931916763758870799171883803429 : Int) * 723665759873471230323285549058957577055877439932290754593146922134868854197387810111889417583351142288197208233817310257547671116890857355) * (403877877083411686811224432408866739230269732750064454677381406150144519980883179420586865947874828669496629883761952964927041107146688751944941834091013204869120 : Int) = (57892435918610414685379947345939372402303561015419924484625657828666035061479319318291539068323635620119476499838729434048705701452524763693669086932835166651031 : Int) * 723665759873471230323285549058957577055877439932290754593146922134868854197387810111889417583351142288197208233817310257547671116890857355 * 36716170643946516982838584764442430839115430250005859516125582377285865452807561765507896904352257151772420898523813905902458282467880795631358348553728473169920 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogP6) / ((1 : Rat) - (q11EdgeS002G019082P00LogY ^ 2))))) = N3.frac (57892435918610414685379947345939372402303561015419924484625657828666035061479319318291539068323635620119476499838729434048705701452524763693669086932835166651031) (403877877083411686811224432408866739230269732750064454677381406150144519980883179420586865947874828669496629883761952964927041107146688751944941834091013204869120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (403877877083411686811224432408866739230269732750064454677381406150144519980883179420586865947874828669496629883761952964927041107146688751944941834091013204869120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1268972534485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (403877877083411686811224432408866739230269732750064454677381406150144519980883179420586865947874828669496629883761952964927041107146688751944941834091013204869120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((57892435918610414685379947345939372402303561015419924484625657828666035061479319318291539068323635620119476499838729434048705701452524763693669086932835166651031 : Int) * 1268972534485 + (1 : Int) * 403877877083411686811224432408866739230269732750064454677381406150144519980883179420586865947874828669496629883761952964927041107146688751944941834091013204869120) * (403877877083411686811224432408866739230269732750064454677381406150144519980883179420586865947874828669496629883761952964927041107146688751944941834091013204869120 : Int) = (57892435918928686252421641864440276844208469955636899186100821296988925589867652909846280620764941030606668104084443314743771021777117668357529313548246475408023 : Int) * 403877877083411686811224432408866739230269732750064454677381406150144519980883179420586865947874828669496629883761952964927041107146688751944941834091013204869120 * 1268972534485 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogP6) / ((1 : Rat) - (q11EdgeS002G019082P00LogY ^ 2))))) + ((q11EdgeS002G019082P00LogUp - q11EdgeS002G019082P00LogDown) / q11EdgeS002G019082P00LogDown)) = N3.frac (57892435918928686252421641864440276844208469955636899186100821296988925589867652909846280620764941030606668104084443314743771021777117668357529313548246475408023) (403877877083411686811224432408866739230269732750064454677381406150144519980883179420586865947874828669496629883761952964927041107146688751944941834091013204869120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G019082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (403877877083411686811224432408866739230269732750064454677381406150144519980883179420586865947874828669496629883761952964927041107146688751944941834091013204869120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (38516795833913010293123667946707414553667996668821759670007839789404346464241331045206724734103663317632353771568484589092926130976361155695432837876416512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((57892435918928686252421641864440276844208469955636899186100821296988925589867652909846280620764941030606668104084443314743771021777117668357529313548246475408023 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 403877877083411686811224432408866739230269732750064454677381406150144519980883179420586865947874828669496629883761952964927041107146688751944941834091013204869120) * (38516795833913010293123667946707414553667996668821759670007839789404346464241331045206724734103663317632353771568484589092926130976361155695432837876416512000000000000000000000 : Int) = (58916669797967396062662154573462505393216206409054064908456831214842140625930644528551039835503016970229670309896578755354884164210014061634746270877892991751081296320946354407 : Int) * 403877877083411686811224432408866739230269732750064454677381406150144519980883179420586865947874828669496629883761952964927041107146688751944941834091013204869120 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogP6) / ((1 : Rat) - (q11EdgeS002G019082P00LogY ^ 2))))) + ((q11EdgeS002G019082P00LogUp - q11EdgeS002G019082P00LogDown) / q11EdgeS002G019082P00LogDown)) + ((q11EdgeS002G019082P00LogK : Rat) * L2.hi)) = N3.frac (58916669797967396062662154573462505393216206409054064908456831214842140625930644528551039835503016970229670309896578755354884164210014061634746270877892991751081296320946354407) (38516795833913010293123667946707414553667996668821759670007839789404346464241331045206724734103663317632353771568484589092926130976361155695432837876416512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (38516795833913010293123667946707414553667996668821759670007839789404346464241331045206724734103663317632353771568484589092926130976361155695432837876416512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1681852348051 : Int) * 38516795833913010293123667946707414553667996668821759670007839789404346464241331045206724734103663317632353771568484589092926130976361155695432837876416512000000000000000000000 ≤ (58916669797936843920006896395917367988751587068664042694616424060464240284978295662623743690677133358676032913719827601256348706860750014069628485766323956227063973430838052633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3065288163058673929381936723882403819071140234165419277402830426277658139100925615959947258584180523878317745715711717848132051760408389287380610095862780227162606351792734208 rfl
  have hInt114 : (58916669797936843920006896395917367988751587068664042694616424060464240284978295662623743690677133358676032913719827601256348706860750014069628485766323956227063973430838052633 : Int) * 1099511627776 < ((1681852348051 : Int)+1) * 38516795833913010293123667946707414553667996668821759670007839789404346464241331045206724734103663317632353771568484589092926130976361155695432837876416512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35451507670854336363741731222825010734596856434656340392605009363126688325140405429246777475519482793754036025852772871244794079215952766408052227780553731772837393648207265791 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogP6) / ((1 : Rat) - (q11EdgeS002G019082P00LogY ^ 2))))) + ((q11EdgeS002G019082P00LogK : Rat) * L2.lo))) = N3.frac (1681852348051) 1099511627776 := root129_rdn_cert (1681852348051 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (38516795833913010293123667946707414553667996668821759670007839789404346464241331045206724734103663317632353771568484589092926130976361155695432837876416512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1681852348052 : Int)-1) * 38516795833913010293123667946707414553667996668821759670007839789404346464241331045206724734103663317632353771568484589092926130976361155695432837876416512000000000000000000000 < (58916669797967396062662154573462505393216206409054064908456831214842140625930644528551039835503016970229670309896578755354884164210014061634746270877892991751081296320946354407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36657724265986155527571176020359704571515887282630645870044158947900153765449893483876677095445714327844178195883046325590067145717353654476428628506518613951926258813561208831 rfl
  have hInt118 : (58916669797967396062662154573462505393216206409054064908456831214842140625930644528551039835503016970229670309896578755354884164210014061634746270877892991751081296320946354407 : Int) * 1099511627776 ≤ (1681852348052 : Int) * 38516795833913010293123667946707414553667996668821759670007839789404346464241331045206724734103663317632353771568484589092926130976361155695432837876416512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1859071567926854765552491926347709982152109386191113799963680841504192698791437561330047638657948989788175575685438263502858985259007501219004209369897898048073741186438791168 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogP6) / ((1 : Rat) - (q11EdgeS002G019082P00LogY ^ 2))))) + ((q11EdgeS002G019082P00LogUp - q11EdgeS002G019082P00LogDown) / q11EdgeS002G019082P00LogDown)) + ((q11EdgeS002G019082P00LogK : Rat) * L2.hi))) = N3.frac (1681852348052) 1099511627776 := root129_rup_cert (1681852348052 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G019082P00LogPositive.lo = N3.frac (1681852348051) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G019082P00LogPositive.hi = N3.frac (420463087013) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1681852348051 : Int) * 1099511627776 = (1681852348051 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogP6) / ((1 : Rat) - (q11EdgeS002G019082P00LogY ^ 2))))) + ((q11EdgeS002G019082P00LogK : Rat) * L2.lo))) = q11EdgeS002G019082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1681852348052 : Int) * 274877906944 = (420463087013 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G019082P00LogY * q11EdgeS002G019082P00LogP6) / ((1 : Rat) - (q11EdgeS002G019082P00LogY ^ 2))))) + ((q11EdgeS002G019082P00LogUp - q11EdgeS002G019082P00LogDown) / q11EdgeS002G019082P00LogDown)) + ((q11EdgeS002G019082P00LogK : Rat) * L2.hi))) = q11EdgeS002G019082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G019082P00LogValue : QI := ⟨((1681852348051 : Rat) / 1099511627776), ((420463087013 : Rat) / 274877906944)⟩
theorem q11EdgeS002G019082P00LogValue_exact : logI q11EdgeS002G019082P00LogArgument = q11EdgeS002G019082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G019082P00LogArgument q11EdgeS002G019082P00LogK q11EdgeS002G019082P00LogPositive q11EdgeS002G019082P00LogValue q11EdgeS002G019082P00LogK_exact q11EdgeS002G019082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P00LogArgument = N3.frac (7297868733273314157214570749993350438619841) (1580824508048140089032503051281396025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1580824508048140089032503051281396025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580824508048140089032503051281396024999999 rfl
  have hInt7 : (0 : Int) * 1580824508048140089032503051281396025000000 < (7297868733273314157214570749993350438619841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7297868733273314157214570749993350438619840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G019082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082P00LogPositive.lo = N3.frac (1681852348051) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G019082P00LogPositive.hi = N3.frac (420463087013) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G019082P00LogValue.lo = N3.frac (1681852348051) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G019082P00LogValue.hi = N3.frac (420463087013) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1681852348051 : Int) * 1099511627776 = (1681852348051 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G019082P00LogPositive.lo = q11EdgeS002G019082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (420463087013 : Int) * 274877906944 = (420463087013 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G019082P00LogPositive.hi = q11EdgeS002G019082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G019082P00AtanMagnitude : Rat := ((2692575163147072269471 : Rat) / 218878331675000000000)
def q11EdgeS002G019082P00AtanReduced : Rat := ((218878331675000000000 : Rat) / 2692575163147072269471)
def q11EdgeS002G019082P00AtanRatio : Rat := ((218878331675000000000 : Rat) / 2692575163147072269471)
def q11EdgeS002G019082P00AtanDown : Rat := ((44689424837 : Rat) / 549755813888)
def q11EdgeS002G019082P00AtanUp : Rat := ((89378849675 : Rat) / 1099511627776)
def q11EdgeS002G019082P00AtanIndex : Nat := 0
theorem q11EdgeS002G019082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G019082P00AtanArgument = q11EdgeS002G019082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G019082P00AtanArgument = N3.frac (2692575163147072269471) (218878331675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (0 : Int) * 218878331675000000000 ≤ (2692575163147072269471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2692575163147072269471 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G019082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G019082P00AtanMagnitude = N3.frac (2692575163147072269471) (218878331675000000000) := rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2692575163147072269471 : Int) * 218878331675000000000 = (2692575163147072269471 : Int) * 218878331675000000000 := rfl
  have hBridge11 : q11EdgeS002G019082P00AtanArgument = q11EdgeS002G019082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G019082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G019082P00AtanMagnitude = q11EdgeS002G019082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G019082P00AtanMagnitude = N3.frac (2692575163147072269471) (218878331675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt5 : (1 : Int) * 218878331675000000000 < (2692575163147072269471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2473696831472072269470 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G019082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (218878331675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2692575163147072269471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2692575163147072269471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 218878331675000000000 * (2692575163147072269471 : Int) = (218878331675000000000 : Int) * 1 * (2692575163147072269471 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G019082P00AtanMagnitude) = N3.frac (218878331675000000000) (2692575163147072269471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G019082P00AtanReduced = N3.frac (218878331675000000000) (2692575163147072269471) := rfl
  have hInt14 : (2692575163147072269471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2692575163147072269471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (218878331675000000000 : Int) * 2692575163147072269471 = (218878331675000000000 : Int) * 2692575163147072269471 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G019082P00AtanMagnitude) = q11EdgeS002G019082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G019082P00AtanIndex_exact : atIdx q11EdgeS002G019082P00AtanReduced = q11EdgeS002G019082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G019082P00AtanReduced = N3.frac (218878331675000000000) (2692575163147072269471) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2692575163147072269471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2692575163147072269470 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (218878331675000000000 : Int) * 8 < (1 : Int) * 2692575163147072269471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 941548509747072269470 rfl
  have hBridge13 : q11EdgeS002G019082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G019082P00AtanIndex]
theorem q11EdgeS002G019082P00AtanRatio_exact : (q11EdgeS002G019082P00AtanReduced - (q11EdgeS002G019082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G019082P00AtanReduced * ((q11EdgeS002G019082P00AtanIndex : Rat) / 4)) = q11EdgeS002G019082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G019082P00AtanReduced = N3.frac (218878331675000000000) (2692575163147072269471) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G019082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G019082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G019082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G019082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2692575163147072269471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2692575163147072269471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((218878331675000000000 : Int) * 1 - (0 : Int) * 2692575163147072269471) * (2692575163147072269471 : Int) = (218878331675000000000 : Int) * 2692575163147072269471 * 1 := rfl
  have hBridge16 : (q11EdgeS002G019082P00AtanReduced - ((q11EdgeS002G019082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (218878331675000000000) (2692575163147072269471) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2692575163147072269471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (218878331675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2692575163147072269471 * 1 := rfl
  have hBridge22 : (q11EdgeS002G019082P00AtanReduced * ((q11EdgeS002G019082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G019082P00AtanReduced * ((q11EdgeS002G019082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2692575163147072269471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2692575163147072269471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (218878331675000000000 : Int) * 1 * (2692575163147072269471 : Int) = (218878331675000000000 : Int) * 2692575163147072269471 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082P00AtanReduced - ((q11EdgeS002G019082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082P00AtanReduced * ((q11EdgeS002G019082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (218878331675000000000) (2692575163147072269471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G019082P00AtanRatio = N3.frac (218878331675000000000) (2692575163147072269471) := rfl
  have hInt35 : (2692575163147072269471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2692575163147072269471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (218878331675000000000 : Int) * 2692575163147072269471 = (218878331675000000000 : Int) * 2692575163147072269471 := rfl
  have hBridge38 : ((q11EdgeS002G019082P00AtanReduced - ((q11EdgeS002G019082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G019082P00AtanReduced * ((q11EdgeS002G019082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G019082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G019082P00AtanDown_exact : rdn q11EdgeS002G019082P00AtanRatio = q11EdgeS002G019082P00AtanDown := by
  have hBridge1 : q11EdgeS002G019082P00AtanRatio = N3.frac (218878331675000000000) (2692575163147072269471) := rfl
  have hInt2 : 0 < (2692575163147072269471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (89378849674 : Int) * 2692575163147072269471 ≤ (218878331675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2006273478537471497546 rfl
  have hInt4 : (218878331675000000000 : Int) * 1099511627776 < ((89378849674 : Int)+1) * 2692575163147072269471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 686301684609600771924 rfl
  have hBridge5 : (rdn q11EdgeS002G019082P00AtanRatio) = N3.frac (89378849674) 1099511627776 := root129_rdn_cert (89378849674 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082P00AtanDown = N3.frac (44689424837) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89378849674 : Int) * 549755813888 = (44689424837 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G019082P00AtanRatio) = q11EdgeS002G019082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G019082P00AtanUp_exact : rup q11EdgeS002G019082P00AtanRatio = q11EdgeS002G019082P00AtanUp := by
  have hBridge1 : q11EdgeS002G019082P00AtanRatio = N3.frac (218878331675000000000) (2692575163147072269471) := rfl
  have hInt2 : 0 < (2692575163147072269471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((89378849675 : Int)-1) * 2692575163147072269471 < (218878331675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2006273478537471497545 rfl
  have hInt4 : (218878331675000000000 : Int) * 1099511627776 ≤ (89378849675 : Int) * 2692575163147072269471 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 686301684609600771925 rfl
  have hBridge5 : (rup q11EdgeS002G019082P00AtanRatio) = N3.frac (89378849675) 1099511627776 := root129_rup_cert (89378849675 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G019082P00AtanUp = N3.frac (89378849675) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89378849675 : Int) * 1099511627776 = (89378849675 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G019082P00AtanRatio) = q11EdgeS002G019082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G019082P00AtanH0 : Rat := ((8718618414994973020585280333431487520296338044689195578026755115444764857203556017716511895833854611877561977876692339997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G019082P00AtanH1 : Rat := ((9598943527599446668284342251303753101585900084311497827563908945571970954604255589210477377355227 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G019082P00AtanH2 : Rat := ((19041801162026343503752399361287092664968775920426647938764691516330595437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G019082P00AtanH3 : Rat := ((8996815466119389538953751047782434764673808240335 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G019082P00AtanH4 : Rat := ((3306571701709873378152863 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G019082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G019082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G019082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G019082P00AtanP1 : Rat := ((1997144692261872476569 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G019082P00AtanP2 : Rat := ((3988586921829769317189922637480381454011761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G019082P00AtanP3 : Rat := ((7965785200557443854640604451457077219821334460235489033522928009 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G019082P00AtanP4 : Rat := ((15908825632991474333670168929461978166530485857772878064128856097625967648561126321121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G019082P00AtanP5 : Rat := ((31772226673048546614559481212039118311861055578223314605151994436777813038509903859342068218824008242313849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G019082P00AtanP6 : Rat := ((63453733861419996014564900168018383650849817520399936666017273243211520043057162278901573648606260974691342991609504296596704081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G019082P00AtanH6_exact : hsum (-q11EdgeS002G019082P00AtanDown ^ 2) 6 0 = q11EdgeS002G019082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G019082P00AtanDown = N3.frac (44689424837) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44689424837 : Int) * (44689424837 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1997144692261872476569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P00AtanDown ^ 2) = (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) := pow_two q11EdgeS002G019082P00AtanDown
  have hBridge8 : (q11EdgeS002G019082P00AtanDown ^ 2) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P00AtanDown ^ 2)) = N3.frac (-1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G019082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G019082P00AtanH5_exact : hsum (-q11EdgeS002G019082P00AtanDown ^ 2) 5 1 = q11EdgeS002G019082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G019082P00AtanDown = N3.frac (44689424837) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44689424837 : Int) * (44689424837 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1997144692261872476569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P00AtanDown ^ 2) = (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) := pow_two q11EdgeS002G019082P00AtanDown
  have hBridge8 : (q11EdgeS002G019082P00AtanDown ^ 2) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P00AtanDown ^ 2)) = N3.frac (-1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1997144692261872476569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P00AtanDown ^ 2)) * q11EdgeS002G019082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082P00AtanDown ^ 2)) * q11EdgeS002G019082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G019082P00AtanDown ^ 2)) * q11EdgeS002G019082P00AtanH6)) = q11EdgeS002G019082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P00AtanDown ^ 2) 5 0 q11EdgeS002G019082P00AtanH6 q11EdgeS002G019082P00AtanH5 q11EdgeS002G019082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_468a25691c10f6b2 : q11EdgeS002G019082P00AtanH4 = N3.frac (3306571701709873378152863) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G019082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P00AtanH4_exact : hsum (-q11EdgeS002G019082P00AtanDown ^ 2) 4 2 = q11EdgeS002G019082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G019082P00AtanDown = N3.frac (44689424837) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44689424837 : Int) * (44689424837 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1997144692261872476569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P00AtanDown ^ 2) = (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) := pow_two q11EdgeS002G019082P00AtanDown
  have hBridge8 : (q11EdgeS002G019082P00AtanDown ^ 2) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P00AtanDown ^ 2)) = N3.frac (-1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P00AtanH4 = N3.frac (3306571701709873378152863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_468a25691c10f6b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1997144692261872476569 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1997144692261872476569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P00AtanDown ^ 2)) * q11EdgeS002G019082P00AtanH5) = N3.frac (-1997144692261872476569) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1997144692261872476569 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3306571701709873378152863 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082P00AtanDown ^ 2)) * q11EdgeS002G019082P00AtanH5)) = N3.frac (3306571701709873378152863) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3306571701709873378152863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3306571701709873378152863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G019082P00AtanDown ^ 2)) * q11EdgeS002G019082P00AtanH5)) = q11EdgeS002G019082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P00AtanDown ^ 2) 4 1 q11EdgeS002G019082P00AtanH5 q11EdgeS002G019082P00AtanH4 q11EdgeS002G019082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ec29a97dd4a18ee6 : q11EdgeS002G019082P00AtanH3 = N3.frac (8996815466119389538953751047782434764673808240335) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G019082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P00AtanH3_exact : hsum (-q11EdgeS002G019082P00AtanDown ^ 2) 3 3 = q11EdgeS002G019082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G019082P00AtanDown = N3.frac (44689424837) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44689424837 : Int) * (44689424837 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1997144692261872476569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P00AtanDown ^ 2) = (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) := pow_two q11EdgeS002G019082P00AtanDown
  have hBridge8 : (q11EdgeS002G019082P00AtanDown ^ 2) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P00AtanDown ^ 2)) = N3.frac (-1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P00AtanH3 = N3.frac (8996815466119389538953751047782434764673808240335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec29a97dd4a18ee6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P00AtanH4 = N3.frac (3306571701709873378152863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_468a25691c10f6b2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1997144692261872476569 : Int) * (3306571701709873378152863 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6603702123653181061649836378509488492467767047 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P00AtanDown ^ 2)) * q11EdgeS002G019082P00AtanH4) = N3.frac (-6603702123653181061649836378509488492467767047) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6603702123653181061649836378509488492467767047 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8996815466119389538953751047782434764673808240335 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082P00AtanDown ^ 2)) * q11EdgeS002G019082P00AtanH4)) = N3.frac (8996815466119389538953751047782434764673808240335) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8996815466119389538953751047782434764673808240335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8996815466119389538953751047782434764673808240335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G019082P00AtanDown ^ 2)) * q11EdgeS002G019082P00AtanH4)) = q11EdgeS002G019082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P00AtanDown ^ 2) 3 2 q11EdgeS002G019082P00AtanH4 q11EdgeS002G019082P00AtanH3 q11EdgeS002G019082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6be00e0c2c7e1084 : q11EdgeS002G019082P00AtanH2 = N3.frac (19041801162026343503752399361287092664968775920426647938764691516330595437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G019082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P00AtanH2_exact : hsum (-q11EdgeS002G019082P00AtanDown ^ 2) 2 4 = q11EdgeS002G019082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G019082P00AtanDown = N3.frac (44689424837) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44689424837 : Int) * (44689424837 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1997144692261872476569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P00AtanDown ^ 2) = (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) := pow_two q11EdgeS002G019082P00AtanDown
  have hBridge8 : (q11EdgeS002G019082P00AtanDown ^ 2) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P00AtanDown ^ 2)) = N3.frac (-1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P00AtanH2 = N3.frac (19041801162026343503752399361287092664968775920426647938764691516330595437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6be00e0c2c7e1084
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P00AtanH3 = N3.frac (8996815466119389538953751047782434764673808240335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec29a97dd4a18ee6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1997144692261872476569 : Int) * (8996815466119389538953751047782434764673808240335 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-17967942255419863003348777788964377845139630085932718429165126408210615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P00AtanDown ^ 2)) * q11EdgeS002G019082P00AtanH3) = N3.frac (-17967942255419863003348777788964377845139630085932718429165126408210615) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-17967942255419863003348777788964377845139630085932718429165126408210615 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19041801162026343503752399361287092664968775920426647938764691516330595437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082P00AtanDown ^ 2)) * q11EdgeS002G019082P00AtanH3)) = N3.frac (19041801162026343503752399361287092664968775920426647938764691516330595437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19041801162026343503752399361287092664968775920426647938764691516330595437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19041801162026343503752399361287092664968775920426647938764691516330595437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G019082P00AtanDown ^ 2)) * q11EdgeS002G019082P00AtanH3)) = q11EdgeS002G019082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P00AtanDown ^ 2) 2 3 q11EdgeS002G019082P00AtanH3 q11EdgeS002G019082P00AtanH2 q11EdgeS002G019082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_04ac0a0a4bbbbd3d : q11EdgeS002G019082P00AtanH1 = N3.frac (9598943527599446668284342251303753101585900084311497827563908945571970954604255589210477377355227) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G019082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P00AtanH1_exact : hsum (-q11EdgeS002G019082P00AtanDown ^ 2) 1 5 = q11EdgeS002G019082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G019082P00AtanDown = N3.frac (44689424837) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44689424837 : Int) * (44689424837 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1997144692261872476569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P00AtanDown ^ 2) = (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) := pow_two q11EdgeS002G019082P00AtanDown
  have hBridge8 : (q11EdgeS002G019082P00AtanDown ^ 2) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P00AtanDown ^ 2)) = N3.frac (-1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P00AtanH1 = N3.frac (9598943527599446668284342251303753101585900084311497827563908945571970954604255589210477377355227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_04ac0a0a4bbbbd3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P00AtanH2 = N3.frac (19041801162026343503752399361287092664968775920426647938764691516330595437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6be00e0c2c7e1084
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1997144692261872476569 : Int) * (19041801162026343503752399361287092664968775920426647938764691516330595437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-38029232121846867521322087078405852969270709914806661845595183469684448820118767338433600815653 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P00AtanDown ^ 2)) * q11EdgeS002G019082P00AtanH2) = N3.frac (-38029232121846867521322087078405852969270709914806661845595183469684448820118767338433600815653) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-38029232121846867521322087078405852969270709914806661845595183469684448820118767338433600815653 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9598943527599446668284342251303753101585900084311497827563908945571970954604255589210477377355227 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082P00AtanDown ^ 2)) * q11EdgeS002G019082P00AtanH2)) = N3.frac (9598943527599446668284342251303753101585900084311497827563908945571970954604255589210477377355227) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9598943527599446668284342251303753101585900084311497827563908945571970954604255589210477377355227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9598943527599446668284342251303753101585900084311497827563908945571970954604255589210477377355227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G019082P00AtanDown ^ 2)) * q11EdgeS002G019082P00AtanH2)) = q11EdgeS002G019082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P00AtanDown ^ 2) 1 4 q11EdgeS002G019082P00AtanH2 q11EdgeS002G019082P00AtanH1 q11EdgeS002G019082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_df996b5d8e0a5f47 : q11EdgeS002G019082P00AtanH0 = N3.frac (8718618414994973020585280333431487520296338044689195578026755115444764857203556017716511895833854611877561977876692339997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G019082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P00AtanH0_exact : hsum (-q11EdgeS002G019082P00AtanDown ^ 2) 0 6 = q11EdgeS002G019082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G019082P00AtanDown = N3.frac (44689424837) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44689424837 : Int) * (44689424837 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1997144692261872476569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G019082P00AtanDown ^ 2) = (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) := pow_two q11EdgeS002G019082P00AtanDown
  have hBridge8 : (q11EdgeS002G019082P00AtanDown ^ 2) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G019082P00AtanDown ^ 2)) = N3.frac (-1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G019082P00AtanH0 = N3.frac (8718618414994973020585280333431487520296338044689195578026755115444764857203556017716511895833854611877561977876692339997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_df996b5d8e0a5f47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G019082P00AtanH1 = N3.frac (9598943527599446668284342251303753101585900084311497827563908945571970954604255589210477377355227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_04ac0a0a4bbbbd3d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1997144692261872476569 : Int) * (9598943527599446668284342251303753101585900084311497827563908945571970954604255589210477377355227 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-19170479117466689529719599176360277118144935929221875057458429880766402843665407470715788849424280627715845253747176163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G019082P00AtanDown ^ 2)) * q11EdgeS002G019082P00AtanH1) = N3.frac (-19170479117466689529719599176360277118144935929221875057458429880766402843665407470715788849424280627715845253747176163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-19170479117466689529719599176360277118144935929221875057458429880766402843665407470715788849424280627715845253747176163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8718618414994973020585280333431487520296338044689195578026755115444764857203556017716511895833854611877561977876692339997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082P00AtanDown ^ 2)) * q11EdgeS002G019082P00AtanH1)) = N3.frac (8718618414994973020585280333431487520296338044689195578026755115444764857203556017716511895833854611877561977876692339997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8718618414994973020585280333431487520296338044689195578026755115444764857203556017716511895833854611877561977876692339997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8718618414994973020585280333431487520296338044689195578026755115444764857203556017716511895833854611877561977876692339997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G019082P00AtanDown ^ 2)) * q11EdgeS002G019082P00AtanH1)) = q11EdgeS002G019082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G019082P00AtanDown ^ 2) 0 5 q11EdgeS002G019082P00AtanH1 q11EdgeS002G019082P00AtanH0 q11EdgeS002G019082P00AtanH1_exact hBridge33
theorem q11EdgeS002G019082P00AtanP0_exact : (q11EdgeS002G019082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G019082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G019082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G019082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_816e6f257c7eda71 : q11EdgeS002G019082P00AtanP1 = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G019082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P00AtanP1_exact : (q11EdgeS002G019082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G019082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G019082P00AtanP1 = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_816e6f257c7eda71
  have hBridge2 : q11EdgeS002G019082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G019082P00AtanDown = N3.frac (44689424837) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44689424837 : Int) * (44689424837 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1997144692261872476569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P00AtanDown ^ 2) = (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) := pow_two q11EdgeS002G019082P00AtanDown
  have hBridge10 : (q11EdgeS002G019082P00AtanDown ^ 2) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1997144692261872476569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1997144692261872476569 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P00AtanP0 * (q11EdgeS002G019082P00AtanDown ^ 2)) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1997144692261872476569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1997144692261872476569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P00AtanP0 * (q11EdgeS002G019082P00AtanDown ^ 2)) = q11EdgeS002G019082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P00AtanDown ^ 2) 0 q11EdgeS002G019082P00AtanP0 q11EdgeS002G019082P00AtanP1 q11EdgeS002G019082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1211c98026aa2689 : q11EdgeS002G019082P00AtanP2 = N3.frac (3988586921829769317189922637480381454011761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G019082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P00AtanP2_exact : (q11EdgeS002G019082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G019082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G019082P00AtanP2 = N3.frac (3988586921829769317189922637480381454011761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1211c98026aa2689
  have hBridge2 : q11EdgeS002G019082P00AtanP1 = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_816e6f257c7eda71
  have hBridge3 : q11EdgeS002G019082P00AtanDown = N3.frac (44689424837) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44689424837 : Int) * (44689424837 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1997144692261872476569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P00AtanDown ^ 2) = (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) := pow_two q11EdgeS002G019082P00AtanDown
  have hBridge10 : (q11EdgeS002G019082P00AtanDown ^ 2) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1997144692261872476569 : Int) * (1997144692261872476569 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3988586921829769317189922637480381454011761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P00AtanP1 * (q11EdgeS002G019082P00AtanDown ^ 2)) = N3.frac (3988586921829769317189922637480381454011761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3988586921829769317189922637480381454011761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3988586921829769317189922637480381454011761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P00AtanP1 * (q11EdgeS002G019082P00AtanDown ^ 2)) = q11EdgeS002G019082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P00AtanDown ^ 2) 1 q11EdgeS002G019082P00AtanP1 q11EdgeS002G019082P00AtanP2 q11EdgeS002G019082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fce5a056aac6c93d : q11EdgeS002G019082P00AtanP3 = N3.frac (7965785200557443854640604451457077219821334460235489033522928009) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G019082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P00AtanP3_exact : (q11EdgeS002G019082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G019082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G019082P00AtanP3 = N3.frac (7965785200557443854640604451457077219821334460235489033522928009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fce5a056aac6c93d
  have hBridge2 : q11EdgeS002G019082P00AtanP2 = N3.frac (3988586921829769317189922637480381454011761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1211c98026aa2689
  have hBridge3 : q11EdgeS002G019082P00AtanDown = N3.frac (44689424837) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44689424837 : Int) * (44689424837 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1997144692261872476569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P00AtanDown ^ 2) = (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) := pow_two q11EdgeS002G019082P00AtanDown
  have hBridge10 : (q11EdgeS002G019082P00AtanDown ^ 2) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3988586921829769317189922637480381454011761 : Int) * (1997144692261872476569 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7965785200557443854640604451457077219821334460235489033522928009 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P00AtanP2 * (q11EdgeS002G019082P00AtanDown ^ 2)) = N3.frac (7965785200557443854640604451457077219821334460235489033522928009) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7965785200557443854640604451457077219821334460235489033522928009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7965785200557443854640604451457077219821334460235489033522928009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P00AtanP2 * (q11EdgeS002G019082P00AtanDown ^ 2)) = q11EdgeS002G019082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P00AtanDown ^ 2) 2 q11EdgeS002G019082P00AtanP2 q11EdgeS002G019082P00AtanP3 q11EdgeS002G019082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_39130c186078f28a : q11EdgeS002G019082P00AtanP4 = N3.frac (15908825632991474333670168929461978166530485857772878064128856097625967648561126321121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G019082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P00AtanP4_exact : (q11EdgeS002G019082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G019082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G019082P00AtanP4 = N3.frac (15908825632991474333670168929461978166530485857772878064128856097625967648561126321121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_39130c186078f28a
  have hBridge2 : q11EdgeS002G019082P00AtanP3 = N3.frac (7965785200557443854640604451457077219821334460235489033522928009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fce5a056aac6c93d
  have hBridge3 : q11EdgeS002G019082P00AtanDown = N3.frac (44689424837) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44689424837 : Int) * (44689424837 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1997144692261872476569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P00AtanDown ^ 2) = (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) := pow_two q11EdgeS002G019082P00AtanDown
  have hBridge10 : (q11EdgeS002G019082P00AtanDown ^ 2) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7965785200557443854640604451457077219821334460235489033522928009 : Int) * (1997144692261872476569 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (15908825632991474333670168929461978166530485857772878064128856097625967648561126321121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P00AtanP3 * (q11EdgeS002G019082P00AtanDown ^ 2)) = N3.frac (15908825632991474333670168929461978166530485857772878064128856097625967648561126321121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15908825632991474333670168929461978166530485857772878064128856097625967648561126321121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (15908825632991474333670168929461978166530485857772878064128856097625967648561126321121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P00AtanP3 * (q11EdgeS002G019082P00AtanDown ^ 2)) = q11EdgeS002G019082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P00AtanDown ^ 2) 3 q11EdgeS002G019082P00AtanP3 q11EdgeS002G019082P00AtanP4 q11EdgeS002G019082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2f820e695f7e3493 : q11EdgeS002G019082P00AtanP5 = N3.frac (31772226673048546614559481212039118311861055578223314605151994436777813038509903859342068218824008242313849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G019082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P00AtanP5_exact : (q11EdgeS002G019082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G019082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G019082P00AtanP5 = N3.frac (31772226673048546614559481212039118311861055578223314605151994436777813038509903859342068218824008242313849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f820e695f7e3493
  have hBridge2 : q11EdgeS002G019082P00AtanP4 = N3.frac (15908825632991474333670168929461978166530485857772878064128856097625967648561126321121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_39130c186078f28a
  have hBridge3 : q11EdgeS002G019082P00AtanDown = N3.frac (44689424837) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44689424837 : Int) * (44689424837 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1997144692261872476569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P00AtanDown ^ 2) = (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) := pow_two q11EdgeS002G019082P00AtanDown
  have hBridge10 : (q11EdgeS002G019082P00AtanDown ^ 2) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15908825632991474333670168929461978166530485857772878064128856097625967648561126321121 : Int) * (1997144692261872476569 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (31772226673048546614559481212039118311861055578223314605151994436777813038509903859342068218824008242313849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P00AtanP4 * (q11EdgeS002G019082P00AtanDown ^ 2)) = N3.frac (31772226673048546614559481212039118311861055578223314605151994436777813038509903859342068218824008242313849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31772226673048546614559481212039118311861055578223314605151994436777813038509903859342068218824008242313849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (31772226673048546614559481212039118311861055578223314605151994436777813038509903859342068218824008242313849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P00AtanP4 * (q11EdgeS002G019082P00AtanDown ^ 2)) = q11EdgeS002G019082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P00AtanDown ^ 2) 4 q11EdgeS002G019082P00AtanP4 q11EdgeS002G019082P00AtanP5 q11EdgeS002G019082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_96c392938af88943 : q11EdgeS002G019082P00AtanP6 = N3.frac (63453733861419996014564900168018383650849817520399936666017273243211520043057162278901573648606260974691342991609504296596704081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G019082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P00AtanP6_exact : (q11EdgeS002G019082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G019082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G019082P00AtanP6 = N3.frac (63453733861419996014564900168018383650849817520399936666017273243211520043057162278901573648606260974691342991609504296596704081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_96c392938af88943
  have hBridge2 : q11EdgeS002G019082P00AtanP5 = N3.frac (31772226673048546614559481212039118311861055578223314605151994436777813038509903859342068218824008242313849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f820e695f7e3493
  have hBridge3 : q11EdgeS002G019082P00AtanDown = N3.frac (44689424837) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44689424837 : Int) * (44689424837 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1997144692261872476569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G019082P00AtanDown ^ 2) = (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanDown) := pow_two q11EdgeS002G019082P00AtanDown
  have hBridge10 : (q11EdgeS002G019082P00AtanDown ^ 2) = N3.frac (1997144692261872476569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31772226673048546614559481212039118311861055578223314605151994436777813038509903859342068218824008242313849 : Int) * (1997144692261872476569 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (63453733861419996014564900168018383650849817520399936666017273243211520043057162278901573648606260974691342991609504296596704081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G019082P00AtanP5 * (q11EdgeS002G019082P00AtanDown ^ 2)) = N3.frac (63453733861419996014564900168018383650849817520399936666017273243211520043057162278901573648606260974691342991609504296596704081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63453733861419996014564900168018383650849817520399936666017273243211520043057162278901573648606260974691342991609504296596704081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (63453733861419996014564900168018383650849817520399936666017273243211520043057162278901573648606260974691342991609504296596704081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G019082P00AtanP5 * (q11EdgeS002G019082P00AtanDown ^ 2)) = q11EdgeS002G019082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G019082P00AtanDown ^ 2) 5 q11EdgeS002G019082P00AtanP5 q11EdgeS002G019082P00AtanP6 q11EdgeS002G019082P00AtanP5_exact hBridge19
def q11EdgeS002G019082P00AtanSeries : QI := ⟨((1530859909415333610146325950580298443740676564273763705846572745584098822598690898781574330230251899172103908808880301361381785541247806576171946063172553603 : Rat) / (45045 * 2 ^ 507)), ((1530859909432518686848361276035951326383859276377002490666310038390379950082743306249608105855896396837063530392657459551543368969542858733172799718001128573 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G019082P00AtanShifted : QI := ⟨((1530859909415333610146325950580298443740676564273763705846572745584098822598690898781574330230251899172103908808880301361381785541247806576171946063172553603 : Rat) / (45045 * 2 ^ 507)), ((1530859909432518686848361276035951326383859276377002490666310038390379950082743306249608105855896396837063530392657459551543368969542858733172799718001128573 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G019082P00AtanPositive : QI := ⟨((536264371929109904928532382347712682695118231305234212940789248270999336381410118276394033569335163365667015206996812845107079063776287524946594780247230528462614007132471 : Rat) / (859165191650390625 * 2 ^ 507)), ((536264371929437684255856357884298856275009797681636920522484050040699337786880171332359525772388362742207741647835096077907239766818730913544300165461818613432245153681097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G019082P00AtanValue : QI := ⟨((818963035675 : Rat) / 549755813888), ((204740758919 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_44a9bf70ff02a915 : q11EdgeS002G019082P00AtanSeries.lo = N3.frac (1530859909415333610146325950580298443740676564273763705846572745584098822598690898781574330230251899172103908808880301361381785541247806576171946063172553603) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G019082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c35a26fff8220267 : q11EdgeS002G019082P00AtanSeries.hi = N3.frac (1530859909432518686848361276035951326383859276377002490666310038390379950082743306249608105855896396837063530392657459551543368969542858733172799718001128573) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G019082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P00AtanSeries_exact : atser q11EdgeS002G019082P00AtanRatio = q11EdgeS002G019082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G019082P00AtanRatio q11EdgeS002G019082P00AtanDown q11EdgeS002G019082P00AtanUp q11EdgeS002G019082P00AtanH0 q11EdgeS002G019082P00AtanP6 q11EdgeS002G019082P00AtanSeries
    q11EdgeS002G019082P00AtanDown_exact q11EdgeS002G019082P00AtanUp_exact q11EdgeS002G019082P00AtanH0_exact q11EdgeS002G019082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P00AtanDown = N3.frac (44689424837) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G019082P00AtanUp = N3.frac (89378849675) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G019082P00AtanH0 = N3.frac (8718618414994973020585280333431487520296338044689195578026755115444764857203556017716511895833854611877561977876692339997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_df996b5d8e0a5f47
  have hBridge7 : q11EdgeS002G019082P00AtanP6 = N3.frac (63453733861419996014564900168018383650849817520399936666017273243211520043057162278901573648606260974691342991609504296596704081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_96c392938af88943
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (44689424837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44689424837 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G019082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (44689424837 : Int) * (8718618414994973020585280333431487520296338044689195578026755115444764857203556017716511895833854611877561977876692339997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (389630042339401920536288739209460759827386711014481352810219441506674076911137354662861098742683419117488113457129499182469580305489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanH0) = N3.frac (389630042339401920536288739209460759827386711014481352810219441506674076911137354662861098742683419117488113457129499182469580305489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44689424837 : Int) * (63453733861419996014564900168018383650849817520399936666017273243211520043057162278901573648606260974691342991609504296596704081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2835710870026930685981737663317066227398882571253078683815539304746192445456722057357483506490409349636075131898119663917586961929780659797 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanP6) = N3.frac (2835710870026930685981737663317066227398882571253078683815539304746192445456722057357483506490409349636075131898119663917586961929780659797) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2835710870026930685981737663317066227398882571253078683815539304746192445456722057357483506490409349636075131898119663917586961929780659797 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2835710870026930685981737663317066227398882571253078683815539304746192445456722057357483506490409349636075131898119663917586961929780659797 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanP6) / (13 : Rat)) = N3.frac (2835710870026930685981737663317066227398882571253078683815539304746192445456722057357483506490409349636075131898119663917586961929780659797) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((389630042339401920536288739209460759827386711014481352810219441506674076911137354662861098742683419117488113457129499182469580305489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2835710870026930685981737663317066227398882571253078683815539304746192445456722057357483506490409349636075131898119663917586961929780659797 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1530859909415333610146325950580298443740676564273763705846572745584098822598690898781574330230251899172103908808880301361381785541247806576171946063172553603 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanH0) - ((q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanP6) / (13 : Rat))) = N3.frac (1530859909415333610146325950580298443740676564273763705846572745584098822598690898781574330230251899172103908808880301361381785541247806576171946063172553603) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((389630042339401920536288739209460759827386711014481352810219441506674076911137354662861098742683419117488113457129499182469580305489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2835710870026930685981737663317066227398882571253078683815539304746192445456722057357483506490409349636075131898119663917586961929780659797 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1530859909415353261622655237209952297182683351542719580102791529419377664286072789895221345314109386532803887345673279362045839510518755453818119443144946813 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanH0) + ((q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanP6) / (13 : Rat))) = N3.frac (1530859909415353261622655237209952297182683351542719580102791529419377664286072789895221345314109386532803887345673279362045839510518755453818119443144946813) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((89378849675 : Int) * 549755813888 - (44689424837 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G019082P00AtanUp - q11EdgeS002G019082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1530859909415353261622655237209952297182683351542719580102791529419377664286072789895221345314109386532803887345673279362045839510518755453818119443144946813 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1530859909432518686848361276035951326383859276377002490666310038390379950082743306249608105855896396837063530392657459551543368969542858733172799718001128573 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanH0) + ((q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G019082P00AtanUp - q11EdgeS002G019082P00AtanDown)) = N3.frac (1530859909432518686848361276035951326383859276377002490666310038390379950082743306249608105855896396837063530392657459551543368969542858733172799718001128573) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G019082P00AtanSeries.lo = N3.frac (1530859909415333610146325950580298443740676564273763705846572745584098822598690898781574330230251899172103908808880301361381785541247806576171946063172553603) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44a9bf70ff02a915
  have hBridge52 : q11EdgeS002G019082P00AtanSeries.hi = N3.frac (1530859909432518686848361276035951326383859276377002490666310038390379950082743306249608105855896396837063530392657459551543368969542858733172799718001128573) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c35a26fff8220267
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1530859909415333610146325950580298443740676564273763705846572745584098822598690898781574330230251899172103908808880301361381785541247806576171946063172553603 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1530859909415333610146325950580298443740676564273763705846572745584098822598690898781574330230251899172103908808880301361381785541247806576171946063172553603 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanH0) - ((q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanP6) / (13 : Rat))) = q11EdgeS002G019082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1530859909432518686848361276035951326383859276377002490666310038390379950082743306249608105855896396837063530392657459551543368969542858733172799718001128573 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1530859909432518686848361276035951326383859276377002490666310038390379950082743306249608105855896396837063530392657459551543368969542858733172799718001128573 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanH0) + ((q11EdgeS002G019082P00AtanDown * q11EdgeS002G019082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G019082P00AtanUp - q11EdgeS002G019082P00AtanDown)) = q11EdgeS002G019082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c9ce9b981cc0c11a : q11EdgeS002G019082P00AtanShifted.lo = N3.frac (1530859909415333610146325950580298443740676564273763705846572745584098822598690898781574330230251899172103908808880301361381785541247806576171946063172553603) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G019082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72ab5112a267cd28 : q11EdgeS002G019082P00AtanShifted.hi = N3.frac (1530859909432518686848361276035951326383859276377002490666310038390379950082743306249608105855896396837063530392657459551543368969542858733172799718001128573) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G019082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P00AtanShifted_exact : atanS q11EdgeS002G019082P00AtanReduced = q11EdgeS002G019082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G019082P00AtanReduced q11EdgeS002G019082P00AtanRatio q11EdgeS002G019082P00AtanIndex q11EdgeS002G019082P00AtanSeries q11EdgeS002G019082P00AtanShifted
    q11EdgeS002G019082P00AtanIndex_exact q11EdgeS002G019082P00AtanRatio_exact q11EdgeS002G019082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P00AtanSeries.lo = N3.frac (1530859909415333610146325950580298443740676564273763705846572745584098822598690898781574330230251899172103908808880301361381785541247806576171946063172553603) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44a9bf70ff02a915
  have hBridge5 : q11EdgeS002G019082P00AtanSeries.hi = N3.frac (1530859909432518686848361276035951326383859276377002490666310038390379950082743306249608105855896396837063530392657459551543368969542858733172799718001128573) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c35a26fff8220267
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1530859909415333610146325950580298443740676564273763705846572745584098822598690898781574330230251899172103908808880301361381785541247806576171946063172553603 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1530859909415333610146325950580298443740676564273763705846572745584098822598690898781574330230251899172103908808880301361381785541247806576171946063172553603 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G019082P00AtanSeries.lo) = N3.frac (1530859909415333610146325950580298443740676564273763705846572745584098822598690898781574330230251899172103908808880301361381785541247806576171946063172553603) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1530859909432518686848361276035951326383859276377002490666310038390379950082743306249608105855896396837063530392657459551543368969542858733172799718001128573 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1530859909432518686848361276035951326383859276377002490666310038390379950082743306249608105855896396837063530392657459551543368969542858733172799718001128573 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G019082P00AtanSeries.hi) = N3.frac (1530859909432518686848361276035951326383859276377002490666310038390379950082743306249608105855896396837063530392657459551543368969542858733172799718001128573) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G019082P00AtanShifted.lo = N3.frac (1530859909415333610146325950580298443740676564273763705846572745584098822598690898781574330230251899172103908808880301361381785541247806576171946063172553603) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c9ce9b981cc0c11a
  have hBridge17 : q11EdgeS002G019082P00AtanShifted.hi = N3.frac (1530859909432518686848361276035951326383859276377002490666310038390379950082743306249608105855896396837063530392657459551543368969542858733172799718001128573) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_72ab5112a267cd28
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1530859909415333610146325950580298443740676564273763705846572745584098822598690898781574330230251899172103908808880301361381785541247806576171946063172553603 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1530859909415333610146325950580298443740676564273763705846572745584098822598690898781574330230251899172103908808880301361381785541247806576171946063172553603 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G019082P00AtanSeries.lo) = q11EdgeS002G019082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1530859909432518686848361276035951326383859276377002490666310038390379950082743306249608105855896396837063530392657459551543368969542858733172799718001128573 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1530859909432518686848361276035951326383859276377002490666310038390379950082743306249608105855896396837063530392657459551543368969542858733172799718001128573 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G019082P00AtanSeries.hi) = q11EdgeS002G019082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G019082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0b5f73fb94406079 : q11EdgeS002G019082P00AtanPositive.lo = N3.frac (536264371929109904928532382347712682695118231305234212940789248270999336381410118276394033569335163365667015206996812845107079063776287524946594780247230528462614007132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G019082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91edcbfca4b5f253 : q11EdgeS002G019082P00AtanPositive.hi = N3.frac (536264371929437684255856357884298856275009797681636920522484050040699337786880171332359525772388362742207741647835096077907239766818730913544300165461818613432245153681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G019082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G019082P00AtanPositive_exact : atanP q11EdgeS002G019082P00AtanMagnitude = q11EdgeS002G019082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G019082P00AtanMagnitude q11EdgeS002G019082P00AtanReduced q11EdgeS002G019082P00AtanShifted q11EdgeS002G019082P00AtanPositive
    q11EdgeS002G019082P00AtanReduced_exact q11EdgeS002G019082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P00AtanMagnitude = N3.frac (2692575163147072269471) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (1 : Int) * 218878331675000000000 < (2692575163147072269471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2473696831472072269470 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G019082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G019082P00AtanShifted.lo = N3.frac (1530859909415333610146325950580298443740676564273763705846572745584098822598690898781574330230251899172103908808880301361381785541247806576171946063172553603) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c9ce9b981cc0c11a
  have hBridge24 : q11EdgeS002G019082P00AtanShifted.hi = N3.frac (1530859909432518686848361276035951326383859276377002490666310038390379950082743306249608105855896396837063530392657459551543368969542858733172799718001128573) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_72ab5112a267cd28
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1530859909432518686848361276035951326383859276377002490666310038390379950082743306249608105855896396837063530392657459551543368969542858733172799718001128573 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (536264371929109904928532382347712682695118231305234212940789248270999336381410118276394033569335163365667015206996812845107079063776287524946594780247230528462614007132471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082P00AtanShifted.hi) = N3.frac (536264371929109904928532382347712682695118231305234212940789248270999336381410118276394033569335163365667015206996812845107079063776287524946594780247230528462614007132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1530859909415333610146325950580298443740676564273763705846572745584098822598690898781574330230251899172103908808880301361381785541247806576171946063172553603 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (536264371929437684255856357884298856275009797681636920522484050040699337786880171332359525772388362742207741647835096077907239766818730913544300165461818613432245153681097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082P00AtanShifted.lo) = N3.frac (536264371929437684255856357884298856275009797681636920522484050040699337786880171332359525772388362742207741647835096077907239766818730913544300165461818613432245153681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G019082P00AtanPositive.lo = N3.frac (536264371929109904928532382347712682695118231305234212940789248270999336381410118276394033569335163365667015206996812845107079063776287524946594780247230528462614007132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b5f73fb94406079
  have hBridge46 : q11EdgeS002G019082P00AtanPositive.hi = N3.frac (536264371929437684255856357884298856275009797681636920522484050040699337786880171332359525772388362742207741647835096077907239766818730913544300165461818613432245153681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_91edcbfca4b5f253
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (536264371929109904928532382347712682695118231305234212940789248270999336381410118276394033569335163365667015206996812845107079063776287524946594780247230528462614007132471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (536264371929109904928532382347712682695118231305234212940789248270999336381410118276394033569335163365667015206996812845107079063776287524946594780247230528462614007132471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G019082P00AtanShifted.hi) = q11EdgeS002G019082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (536264371929437684255856357884298856275009797681636920522484050040699337786880171332359525772388362742207741647835096077907239766818730913544300165461818613432245153681097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (536264371929437684255856357884298856275009797681636920522484050040699337786880171332359525772388362742207741647835096077907239766818730913544300165461818613432245153681097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G019082P00AtanShifted.lo) = q11EdgeS002G019082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G019082P00AtanValue_exact : atanI q11EdgeS002G019082P00AtanArgument = q11EdgeS002G019082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G019082P00AtanArgument q11EdgeS002G019082P00AtanMagnitude q11EdgeS002G019082P00AtanPositive q11EdgeS002G019082P00AtanValue
    q11EdgeS002G019082P00AtanMagnitude_exact q11EdgeS002G019082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P00AtanArgument = N3.frac (2692575163147072269471) (218878331675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (218878331675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218878331674999999999 rfl
  have hInt7 : (0 : Int) * 218878331675000000000 ≤ (2692575163147072269471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2692575163147072269471 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G019082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G019082P00AtanPositive.lo = N3.frac (536264371929109904928532382347712682695118231305234212940789248270999336381410118276394033569335163365667015206996812845107079063776287524946594780247230528462614007132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b5f73fb94406079
  have hBridge10 : q11EdgeS002G019082P00AtanPositive.hi = N3.frac (536264371929437684255856357884298856275009797681636920522484050040699337786880171332359525772388362742207741647835096077907239766818730913544300165461818613432245153681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_91edcbfca4b5f253
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1637926071350 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (536264371929109904928532382347712682695118231305234212940789248270999336381410118276394033569335163365667015206996812845107079063776287524946594780247230528462614007132471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 84686757489696922366059939698462827921066616087826513319716340252934698214615124950261049919874447450466815957999026361623066598882452361391351910329425742201263275114496 rfl
  have hInt13 : (536264371929109904928532382347712682695118231305234212940789248270999336381410118276394033569335163365667015206996812845107079063776287524946594780247230528462614007132471 : Int) * 1099511627776 < ((1637926071350 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 275298300939701784994155221174582103259594128453213167935837516377656968921733911487036072416112741902222858569652202638890095806169812116360560993145774257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G019082P00AtanPositive.lo) = N3.frac (1637926071350) 1099511627776 := root129_rdn_cert (1637926071350 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1637926071352 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (536264371929437684255856357884298856275009797681636920522484050040699337786880171332359525772388362742207741647835096077907239766818730913544300165461818613432245153681097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 85098880797604871349311533747279224833296799989774826704656504140208857063967647977023491208849735021400900703780046477695390007222553999412307373147967210190240871350271 rfl
  have hInt17 : (536264371929437684255856357884298856275009797681636920522484050040699337786880171332359525772388362742207741647835096077907239766818730913544300165461818613432245153681097 : Int) * 1099511627776 ≤ (1637926071352 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 274886177631793836010903627125765706347363944551264854550897352490382810072381388460273631127137454331288773823871182522817772397829710478339605530327232789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G019082P00AtanPositive.hi) = N3.frac (1637926071352) 1099511627776 := root129_rup_cert (1637926071352 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G019082P00AtanValue.lo = N3.frac (818963035675) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G019082P00AtanValue.hi = N3.frac (204740758919) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1637926071350 : Int) * 549755813888 = (818963035675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G019082P00AtanPositive.lo) = q11EdgeS002G019082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1637926071352 : Int) * 137438953472 = (204740758919 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G019082P00AtanPositive.hi) = q11EdgeS002G019082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G019082P00 : EV := ⟨⟨((-268632766815 : Rat) / 1099511627776), ((-67158191703 : Rat) / 274877906944)⟩, ⟨((1681852348051 : Rat) / 2199023255552), ((420463087013 : Rat) / 549755813888)⟩, ⟨((818963035675 : Rat) / 549755813888), ((204740758919 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G019082P00AtU_exact : edge q11EdgeS002G019082P00U q11EdgeS002G019082Y = q11EdgeS002G019082P00 := by
  refine q11Edge082_exact q11EdgeS002G019082P00U q11EdgeS002G019082Y q11EdgeS002G019082P00LogArgument q11EdgeS002G019082P00AtanArgument q11EdgeS002G019082P00LogValue q11EdgeS002G019082P00AtanValue q11EdgeS002G019082P00
    q11EdgeS002G019082P00LogArgument_exact q11EdgeS002G019082P00AtanArgument_exact q11EdgeS002G019082P00LogValue_exact q11EdgeS002G019082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G019082P00U = N3.frac (2692575163147072269471) (1257308437913362645000) := rfl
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
  have hInt18 : (0 : Int) * 1257308437913362645000 ≤ (2692575163147072269471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2692575163147072269471 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G019082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251461687582672529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251461687582672528 rfl
  have hInt22 : (0 : Int) * 251461687582672529 ≤ (43775666335000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43775666335000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G019082P00LogValue.lo = N3.frac (1681852348051) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G019082P00LogValue.hi = N3.frac (420463087013) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1681852348051 : Int) * (2199023255552 : Int) = (1681852348051 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P00LogValue.lo) = N3.frac (1681852348051) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (420463087013 : Int) * (549755813888 : Int) = (420463087013 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P00LogValue.hi) = N3.frac (420463087013) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G019082P00AtanValue.lo = N3.frac (818963035675) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G019082P00AtanValue.hi = N3.frac (204740758919) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1681852348051 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-517170907501 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P00LogValue.lo) - (1 : Rat)) = N3.frac (-517170907501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2692575163147072269471 : Int) * (-517170907501 : Int) * (2764850494373242389331485655040000 : Int) = (-1392521540639424496733548687201971 : Int) * 1257308437913362645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1392521540639424496733548687201971) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43775666335000000 : Int) * (818963035675 : Int) * (2160039448729095616665223168 : Int) = (560166446725117210955078125 : Int) * 251461687582672529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G019082Y * q11EdgeS002G019082P00AtanValue.lo) = N3.frac (560166446725117210955078125) (2160039448729095616665223168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2160039448729095616665223168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2764850494373242389331485655040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1392521540639424496733548687201971 : Int) * 2160039448729095616665223168 + (560166446725117210955078125 : Int) * 2764850494373242389331485655040000) * (2764850494373242389331485655040000 : Int) = (-675508488831274466711048687201971 : Int) * 2764850494373242389331485655040000 * 2160039448729095616665223168 := rfl
  have hBridge57 : ((q11EdgeS002G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P00AtanValue.lo)) = N3.frac (-675508488831274466711048687201971) (2764850494373242389331485655040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((420463087013 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-129292726875 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P00LogValue.hi) - (1 : Rat)) = N3.frac (-129292726875) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257308437913362645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1105940197749296955732594262016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2692575163147072269471 : Int) * (-129292726875 : Int) * (1105940197749296955732594262016 : Int) = (-557008616254692768628160645973 : Int) * 1257308437913362645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P00LogValue.hi) - (1 : Rat))) = N3.frac (-557008616254692768628160645973) (1105940197749296955732594262016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251461687582672529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (540009862182273904166305792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (43775666335000000 : Int) * (204740758919 : Int) * (540009862182273904166305792 : Int) = (140041611681450301435390625 : Int) * 251461687582672529 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G019082Y * q11EdgeS002G019082P00AtanValue.hi) = N3.frac (140041611681450301435390625) (540009862182273904166305792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1105940197749296955732594262016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (540009862182273904166305792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1105940197749296955732594262016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-557008616254692768628160645973 : Int) * 540009862182273904166305792 + (140041611681450301435390625 : Int) * 1105940197749296955732594262016) * (1105940197749296955732594262016 : Int) = (-270203395531082551288480645973 : Int) * 1105940197749296955732594262016 * 540009862182273904166305792 := rfl
  have hBridge77 : ((q11EdgeS002G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P00AtanValue.hi)) = N3.frac (-270203395531082551288480645973) (1105940197749296955732594262016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2764850494373242389331485655040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-268632766815 : Int) * 2764850494373242389331485655040000 ≤ (-675508488831274466711048687201971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1924187638666962598450856412053504 rfl
  have hInt80 : (-675508488831274466711048687201971 : Int) * 1099511627776 < ((-268632766815 : Int)+1) * 2764850494373242389331485655040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840662855706279790880629242986495 rfl
  have hBridge81 : (rdn ((q11EdgeS002G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P00AtanValue.lo))) = N3.frac (-268632766815) 1099511627776 := root129_rdn_cert (-268632766815 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1105940197749296955732594262016 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-268632766812 : Int)-1) * 1105940197749296955732594262016 < (-270203395531082551288480645973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127056573376416760040741928959 rfl
  have hInt84 : (-270203395531082551288480645973 : Int) * 1099511627776 ≤ (-268632766812 : Int) * 1105940197749296955732594262016 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978883624372880195691852333056 rfl
  have hBridge85 : (rup ((q11EdgeS002G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P00AtanValue.hi))) = N3.frac (-268632766812) 1099511627776 := root129_rup_cert (-268632766812 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G019082P00.g.lo = N3.frac (-268632766815) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-268632766815 : Int) * 1099511627776 = (-268632766815 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P00AtanValue.lo))) = q11EdgeS002G019082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G019082P00.g.hi = N3.frac (-67158191703) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-268632766812 : Int) * 274877906944 = (-67158191703 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G019082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G019082Y * q11EdgeS002G019082P00AtanValue.hi))) = q11EdgeS002G019082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G019082P00.l.lo = N3.frac (1681852348051) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1681852348051 : Int) * 2199023255552 = (1681852348051 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P00LogValue.lo) = q11EdgeS002G019082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G019082P00.l.hi = N3.frac (420463087013) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (420463087013 : Int) * 549755813888 = (420463087013 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G019082P00LogValue.hi) = q11EdgeS002G019082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G019082P00.a.lo = N3.frac (818963035675) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (818963035675 : Int) * 549755813888 = (818963035675 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G019082P00AtanValue.lo = q11EdgeS002G019082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G019082P00.a.hi = N3.frac (204740758919) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (204740758919 : Int) * 137438953472 = (204740758919 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G019082P00AtanValue.hi = q11EdgeS002G019082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G019082P00_exact : edge (q11EdgeS002G019082X - pinnedEdge 0) q11EdgeS002G019082Y = q11EdgeS002G019082P00 := by
  rw [q11EdgeS002G019082P00U_exact]
  exact q11EdgeS002G019082P00AtU_exact

end Li2Lean.P0.Q11Data
end
