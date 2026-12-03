/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G015.Coordinates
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
def q11EdgeS004G015082E2U : Rat := ((666085601642676049 : Rat) / 5495913327066005000)
def q11EdgeS004G015082E2LogArgument : Rat := ((16142703462391646763703629651958250401 : Rat) / 30205063298621724447301626660025000000)
def q11EdgeS004G015082E2AtanArgument : Rat := ((666085601642676049 : Rat) / 3962200579687500000)
theorem q11EdgeS004G015082E2U_exact : q11EdgeS004G015082X - 2 = q11EdgeS004G015082E2U := by
  have hBridge1 : q11EdgeS004G015082X = N3.frac (11657912255774686049) (5495913327066005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11657912255774686049 : Int) * 1 - (2 : Int) * 5495913327066005000) * (5495913327066005000 : Int) = (666085601642676049 : Int) * 5495913327066005000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G015082X - (2 : Rat)) = N3.frac (666085601642676049) (5495913327066005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G015082E2U = N3.frac (666085601642676049) (5495913327066005000) := rfl
  have hInt9 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (666085601642676049 : Int) * 5495913327066005000 = (666085601642676049 : Int) * 5495913327066005000 := rfl
  have hBridge12 : (q11EdgeS004G015082X - (2 : Rat)) = q11EdgeS004G015082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G015082E2LogArgument_exact : q11EdgeS004G015082E2U ^ 2 + q11EdgeS004G015082Y ^ 2 = q11EdgeS004G015082E2LogArgument := by
  have hBridge1 : q11EdgeS004G015082E2U = N3.frac (666085601642676049) (5495913327066005000) := rfl
  have hInt2 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (666085601642676049 : Int) * (666085601642676049 : Int) * (30205063298621724447301626660025000000 : Int) = (443670028715685726105973401958250401 : Int) * 5495913327066005000 * 5495913327066005000 := rfl
  have hBridge6 : (q11EdgeS004G015082E2U * q11EdgeS004G015082E2U) = N3.frac (443670028715685726105973401958250401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E2U ^ 2) = (q11EdgeS004G015082E2U * q11EdgeS004G015082E2U) := pow_two q11EdgeS004G015082E2U
  have hBridge8 : (q11EdgeS004G015082E2U ^ 2) = N3.frac (443670028715685726105973401958250401) (30205063298621724447301626660025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt10 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (792440115937500 : Int) * (792440115937500 : Int) * (1208202531944868977892065066401 : Int) = (627961337347038441503906250000 : Int) * 1099182665413201 * 1099182665413201 := rfl
  have hBridge14 : (q11EdgeS004G015082Y * q11EdgeS004G015082Y) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G015082Y ^ 2) = (q11EdgeS004G015082Y * q11EdgeS004G015082Y) := pow_two q11EdgeS004G015082Y
  have hBridge16 : (q11EdgeS004G015082Y ^ 2) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := hBridge15.trans hBridge14
  have hInt17 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((443670028715685726105973401958250401 : Int) * 1208202531944868977892065066401 + (627961337347038441503906250000 : Int) * 30205063298621724447301626660025000000) * (30205063298621724447301626660025000000 : Int) = (16142703462391646763703629651958250401 : Int) * 30205063298621724447301626660025000000 * 1208202531944868977892065066401 := rfl
  have hBridge21 : ((q11EdgeS004G015082E2U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = N3.frac (16142703462391646763703629651958250401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G015082E2LogArgument = N3.frac (16142703462391646763703629651958250401) (30205063298621724447301626660025000000) := rfl
  have hInt23 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16142703462391646763703629651958250401 : Int) * 30205063298621724447301626660025000000 = (16142703462391646763703629651958250401 : Int) * 30205063298621724447301626660025000000 := rfl
  have hBridge26 : ((q11EdgeS004G015082E2U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = q11EdgeS004G015082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G015082E2AtanArgument_exact : q11EdgeS004G015082E2U / q11EdgeS004G015082Y = q11EdgeS004G015082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G015082E2U = N3.frac (666085601642676049) (5495913327066005000) := rfl
  have hBridge2 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (792440115937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (666085601642676049 : Int) * 1099182665413201 * (3962200579687500000 : Int) = (666085601642676049 : Int) * 5495913327066005000 * (792440115937500 : Int) := rfl
  have hBridge8 : (q11EdgeS004G015082E2U / q11EdgeS004G015082Y) = N3.frac (666085601642676049) (3962200579687500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G015082E2AtanArgument = N3.frac (666085601642676049) (3962200579687500000) := rfl
  have hInt10 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (666085601642676049 : Int) * 3962200579687500000 = (666085601642676049 : Int) * 3962200579687500000 := rfl
  have hBridge13 : (q11EdgeS004G015082E2U / q11EdgeS004G015082Y) = q11EdgeS004G015082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G015082E2LogK : Int := -1
def q11EdgeS004G015082E2LogDown : Rat := ((1175239395141 : Rat) / 1099511627776)
def q11EdgeS004G015082E2LogUp : Rat := ((587619697571 : Rat) / 549755813888)
def q11EdgeS004G015082E2LogY : Rat := ((75727767365 : Rat) / 2274751022917)
theorem q11EdgeS004G015082E2LogK_exact : logRed q11EdgeS004G015082E2LogArgument = q11EdgeS004G015082E2LogK := by
  have hBridge1 : q11EdgeS004G015082E2LogArgument = N3.frac (16142703462391646763703629651958250401) (30205063298621724447301626660025000000) := rfl
  have hInt2 : (30205063298621724447301626660025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12443384841698032311921564846247090399 : Int) * 16142703462391646763703629651958250401 + (6650205284526464638367511755020193957 : Int) * 30205063298621724447301626660025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G015082E2LogArgument.num = (16142703462391646763703629651958250401 : Int) ∧ q11EdgeS004G015082E2LogArgument.den = (30205063298621724447301626660025000000 : Nat) := N3.canonical hInt2 (-12443384841698032311921564846247090399) (6650205284526464638367511755020193957) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 123 ≤ 16142703462391646763703629651958250401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16142703462391646763703629651958250401 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16142703462391646763703629651958250401 = 123 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 30205063298621724447301626660025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30205063298621724447301626660025000000 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30205063298621724447301626660025000000 = 124 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt12 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15102531649310862223650813330012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16142703462391646763703629651958250401 : Int) * 2 * (15102531649310862223650813330012500000 : Int) = (16142703462391646763703629651958250401 : Int) * 30205063298621724447301626660025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G015082E2LogArgument / pow2z (-1 : Int)) = N3.frac (16142703462391646763703629651958250401) (15102531649310862223650813330012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (15102531649310862223650813330012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15102531649310862223650813330012499999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (16142703462391646763703629651958250401 : Int) * 3 ≤ (4 : Int) * 15102531649310862223650813330012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11982016210068508603492364364175248797 rfl
  have hBridge43 : (q11EdgeS004G015082E2LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (15102531649310862223650813330012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15102531649310862223650813330012499999 rfl
  have hInt46 : (2 : Int) * 15102531649310862223650813330012500000 ≤ (16142703462391646763703629651958250401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18223047088553215843809262295849751203 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G015082E2LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (123 : Int) - 124 = -1 := rfl
  have he : (Nat.log2 q11EdgeS004G015082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G015082E2LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16142703462391646763703629651958250401 : Int) - (Nat.log2 30205063298621724447301626660025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS004G015082E2LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS004G015082E2LogDown_exact : rdn (q11EdgeS004G015082E2LogArgument / pow2z q11EdgeS004G015082E2LogK) = q11EdgeS004G015082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G015082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G015082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G015082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G015082E2LogArgument = N3.frac (16142703462391646763703629651958250401) (30205063298621724447301626660025000000) := rfl
  have hInt11 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15102531649310862223650813330012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (16142703462391646763703629651958250401 : Int) * 2 * (15102531649310862223650813330012500000 : Int) = (16142703462391646763703629651958250401 : Int) * 30205063298621724447301626660025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G015082E2LogArgument / pow2z q11EdgeS004G015082E2LogK) = N3.frac (16142703462391646763703629651958250401) (15102531649310862223650813330012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (15102531649310862223650813330012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1175239395141 : Int) * 15102531649310862223650813330012500000 ≤ (16142703462391646763703629651958250401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5603881980412150307485722427252238176 rfl
  have hInt19 : (16142703462391646763703629651958250401 : Int) * 1099511627776 < ((1175239395141 : Int)+1) * 15102531649310862223650813330012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9498649668898711916165090902760261823 rfl
  have hBridge20 : (rdn (q11EdgeS004G015082E2LogArgument / pow2z q11EdgeS004G015082E2LogK)) = N3.frac (1175239395141) 1099511627776 := root129_rdn_cert (1175239395141 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G015082E2LogDown = N3.frac (1175239395141) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1175239395141 : Int) * 1099511627776 = (1175239395141 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G015082E2LogArgument / pow2z q11EdgeS004G015082E2LogK)) = q11EdgeS004G015082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G015082E2LogUp_exact : rup (q11EdgeS004G015082E2LogArgument / pow2z q11EdgeS004G015082E2LogK) = q11EdgeS004G015082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G015082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G015082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G015082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G015082E2LogArgument = N3.frac (16142703462391646763703629651958250401) (30205063298621724447301626660025000000) := rfl
  have hInt18 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15102531649310862223650813330012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16142703462391646763703629651958250401 : Int) * 2 * (15102531649310862223650813330012500000 : Int) = (16142703462391646763703629651958250401 : Int) * 30205063298621724447301626660025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G015082E2LogArgument / pow2z q11EdgeS004G015082E2LogK) = N3.frac (16142703462391646763703629651958250401) (15102531649310862223650813330012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (15102531649310862223650813330012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1175239395142 : Int)-1) * 15102531649310862223650813330012500000 < (16142703462391646763703629651958250401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5603881980412150307485722427252238175 rfl
  have hInt26 : (16142703462391646763703629651958250401 : Int) * 1099511627776 ≤ (1175239395142 : Int) * 15102531649310862223650813330012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9498649668898711916165090902760261824 rfl
  have hBridge27 : (rup (q11EdgeS004G015082E2LogArgument / pow2z q11EdgeS004G015082E2LogK)) = N3.frac (1175239395142) 1099511627776 := root129_rup_cert (1175239395142 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G015082E2LogUp = N3.frac (587619697571) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1175239395142 : Int) * 549755813888 = (587619697571 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G015082E2LogArgument / pow2z q11EdgeS004G015082E2LogK)) = q11EdgeS004G015082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G015082E2LogY_exact : logCoordinate q11EdgeS004G015082E2LogDown = q11EdgeS004G015082E2LogY := by
  have hBridge1 : q11EdgeS004G015082E2LogDown = N3.frac (1175239395141) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1175239395141 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (75727767365 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G015082E2LogDown - (1 : Rat)) = N3.frac (75727767365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1175239395141 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2274751022917 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G015082E2LogDown + (1 : Rat)) = N3.frac (2274751022917) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75727767365 : Int) * 1099511627776 * (2274751022917 : Int) = (75727767365 : Int) * 1099511627776 * (2274751022917 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G015082E2LogDown - (1 : Rat)) / (q11EdgeS004G015082E2LogDown + (1 : Rat))) = N3.frac (75727767365) (2274751022917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G015082E2LogDown = ((q11EdgeS004G015082E2LogDown - (1 : Rat)) / (q11EdgeS004G015082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G015082E2LogDown = N3.frac (75727767365) (2274751022917) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G015082E2LogY = N3.frac (75727767365) (2274751022917) := rfl
  have hInt23 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75727767365 : Int) * 2274751022917 = (75727767365 : Int) * 2274751022917 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G015082E2LogDown = q11EdgeS004G015082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G015082E2LogH0 : Rat := ((2571771854521248637040506745064373572019071414310475165819624843213811050004965484504206602041768213830508450285416885343263132 : Rat) / 2570821507631245122575738288644780326777858559724430605505988089119191005947156443439662091163584344051027999742287999997270157)
def q11EdgeS004G015082E2LogH1 : Rat := ((165718827491036777988745157194158237529657854100640872710809121435130718861815300613544229093533198311 : Rat) / 496825852699496576521652235204041490494214154307610056117088082255992506546019167030418077453670331413)
def q11EdgeS004G015082E2LogH2 : Rat := ((96090488980460930321340829159844441554391219159822429714937267066571476906592 : Rat) / 480072084308211051058661123175389157303266994282930858285350923935481435413585)
def q11EdgeS004G015082E2LogH3 : Rat := ((2653048580050703400808250612041555417101787569598079 : Rat) / 18555331199435679367695321472363586825382355870644453)
def q11EdgeS004G015082E2LogH4 : Rat := ((56971026631632104482466804 : Rat) / 512274729409931848059700011)
def q11EdgeS004G015082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082E2LogP1 : Rat := ((5734694750087559043225 : Rat) / 5174492216261937859188889)
def q11EdgeS004G015082E2LogP2 : Rat := ((32886723876681811271002527723550477418400625 : Rat) / 26775369696155381482965831850452506241532981054321)
def q11EdgeS004G015082E2LogP3 : Rat := ((188595322763186360593756045255623376725326234686965876734742015625 : Rat) / 138548942080291789627319227467644778442501297051350897052049328697108639369)
def q11EdgeS004G015082E2LogP4 : Rat := ((1081536607341113541386474336494144908715642733513624405475054719154222766755333000390625 : Rat) / 716920422365795925716669892069323940107091131757013067990026092721489908435814093838987124752771041)
def q11EdgeS004G015082E2LogP5 : Rat := ((6202282304146593595494522511392597346610269655777877572887044149341850983655947518517474431899221676259765625 : Rat) / 3709699145211031922908713259227677239217689119371472735217876030475023096604843352726785124334176542642176045804167388163449)
def q11EdgeS004G015082E2LogP6 : Rat := ((35568195768150439426828486085204356254295603677090570591397235479652103577968804526297128285173902107633573835513454524687744140625 : Rat) / 19195809351568049014750078005356734058545615986101549529735477657754788255234593645004711475110016866146084741773395679914984916262043146898496718161)
theorem q11EdgeS004G015082E2LogH6_exact : hsum (q11EdgeS004G015082E2LogY ^ 2) 6 0 = q11EdgeS004G015082E2LogH6 := by
  have hBridge1 : q11EdgeS004G015082E2LogY = N3.frac (75727767365) (2274751022917) := rfl
  have hInt2 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75727767365 : Int) * (75727767365 : Int) * (5174492216261937859188889 : Int) = (5734694750087559043225 : Int) * 2274751022917 * 2274751022917 := rfl
  have hBridge6 : (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) = N3.frac (5734694750087559043225) (5174492216261937859188889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E2LogY ^ 2) = (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) := pow_two q11EdgeS004G015082E2LogY
  have hBridge8 : (q11EdgeS004G015082E2LogY ^ 2) = N3.frac (5734694750087559043225) (5174492216261937859188889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G015082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G015082E2LogH5_exact : hsum (q11EdgeS004G015082E2LogY ^ 2) 5 1 = q11EdgeS004G015082E2LogH5 := by
  have hBridge1 : q11EdgeS004G015082E2LogY = N3.frac (75727767365) (2274751022917) := rfl
  have hInt2 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75727767365 : Int) * (75727767365 : Int) * (5174492216261937859188889 : Int) = (5734694750087559043225 : Int) * 2274751022917 * 2274751022917 := rfl
  have hBridge6 : (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) = N3.frac (5734694750087559043225) (5174492216261937859188889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E2LogY ^ 2) = (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) := pow_two q11EdgeS004G015082E2LogY
  have hBridge8 : (q11EdgeS004G015082E2LogY ^ 2) = N3.frac (5734694750087559043225) (5174492216261937859188889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5734694750087559043225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5174492216261937859188889 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G015082E2LogY ^ 2) * q11EdgeS004G015082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082E2LogY ^ 2) * q11EdgeS004G015082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082E2LogY ^ 2) * q11EdgeS004G015082E2LogH6)) = q11EdgeS004G015082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082E2LogY ^ 2) 5 0 q11EdgeS004G015082E2LogH6 q11EdgeS004G015082E2LogH5 q11EdgeS004G015082E2LogH6_exact hBridge32
theorem q11EdgeS004G015082E2LogH4_exact : hsum (q11EdgeS004G015082E2LogY ^ 2) 4 2 = q11EdgeS004G015082E2LogH4 := by
  have hBridge1 : q11EdgeS004G015082E2LogY = N3.frac (75727767365) (2274751022917) := rfl
  have hInt2 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75727767365 : Int) * (75727767365 : Int) * (5174492216261937859188889 : Int) = (5734694750087559043225 : Int) * 2274751022917 * 2274751022917 := rfl
  have hBridge6 : (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) = N3.frac (5734694750087559043225) (5174492216261937859188889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E2LogY ^ 2) = (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) := pow_two q11EdgeS004G015082E2LogY
  have hBridge8 : (q11EdgeS004G015082E2LogY ^ 2) = N3.frac (5734694750087559043225) (5174492216261937859188889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082E2LogH4 = N3.frac (56971026631632104482466804) (512274729409931848059700011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56919414378881316451077779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5734694750087559043225 : Int) * (1 : Int) * (56919414378881316451077779 : Int) = (5734694750087559043225 : Int) * 5174492216261937859188889 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G015082E2LogY ^ 2) * q11EdgeS004G015082E2LogH5) = N3.frac (5734694750087559043225) (56919414378881316451077779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56919414378881316451077779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (512274729409931848059700011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56919414378881316451077779 + (5734694750087559043225 : Int) * 9) * (512274729409931848059700011 : Int) = (56971026631632104482466804 : Int) * 9 * 56919414378881316451077779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082E2LogY ^ 2) * q11EdgeS004G015082E2LogH5)) = N3.frac (56971026631632104482466804) (512274729409931848059700011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (512274729409931848059700011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (512274729409931848059700011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56971026631632104482466804 : Int) * 512274729409931848059700011 = (56971026631632104482466804 : Int) * 512274729409931848059700011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082E2LogY ^ 2) * q11EdgeS004G015082E2LogH5)) = q11EdgeS004G015082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082E2LogY ^ 2) 4 1 q11EdgeS004G015082E2LogH5 q11EdgeS004G015082E2LogH4 q11EdgeS004G015082E2LogH5_exact hBridge32
theorem q11EdgeS004G015082E2LogH3_exact : hsum (q11EdgeS004G015082E2LogY ^ 2) 3 3 = q11EdgeS004G015082E2LogH3 := by
  have hBridge1 : q11EdgeS004G015082E2LogY = N3.frac (75727767365) (2274751022917) := rfl
  have hInt2 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75727767365 : Int) * (75727767365 : Int) * (5174492216261937859188889 : Int) = (5734694750087559043225 : Int) * 2274751022917 * 2274751022917 := rfl
  have hBridge6 : (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) = N3.frac (5734694750087559043225) (5174492216261937859188889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E2LogY ^ 2) = (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) := pow_two q11EdgeS004G015082E2LogY
  have hBridge8 : (q11EdgeS004G015082E2LogY ^ 2) = N3.frac (5734694750087559043225) (5174492216261937859188889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082E2LogH3 = N3.frac (2653048580050703400808250612041555417101787569598079) (18555331199435679367695321472363586825382355870644453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082E2LogH4 = N3.frac (56971026631632104482466804) (512274729409931848059700011) := rfl
  have hInt19 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (512274729409931848059700011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2650761599919382766813617353194798117911765124377779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5734694750087559043225 : Int) * (56971026631632104482466804 : Int) * (2650761599919382766813617353194798117911765124377779 : Int) = (326711447331519142090465549536757027146063602900 : Int) * 5174492216261937859188889 * 512274729409931848059700011 := rfl
  have hBridge23 : ((q11EdgeS004G015082E2LogY ^ 2) * q11EdgeS004G015082E2LogH4) = N3.frac (326711447331519142090465549536757027146063602900) (2650761599919382766813617353194798117911765124377779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2650761599919382766813617353194798117911765124377779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18555331199435679367695321472363586825382355870644453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2650761599919382766813617353194798117911765124377779 + (326711447331519142090465549536757027146063602900 : Int) * 7) * (18555331199435679367695321472363586825382355870644453 : Int) = (2653048580050703400808250612041555417101787569598079 : Int) * 7 * 2650761599919382766813617353194798117911765124377779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082E2LogY ^ 2) * q11EdgeS004G015082E2LogH4)) = N3.frac (2653048580050703400808250612041555417101787569598079) (18555331199435679367695321472363586825382355870644453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18555331199435679367695321472363586825382355870644453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18555331199435679367695321472363586825382355870644453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2653048580050703400808250612041555417101787569598079 : Int) * 18555331199435679367695321472363586825382355870644453 = (2653048580050703400808250612041555417101787569598079 : Int) * 18555331199435679367695321472363586825382355870644453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082E2LogY ^ 2) * q11EdgeS004G015082E2LogH4)) = q11EdgeS004G015082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082E2LogY ^ 2) 3 2 q11EdgeS004G015082E2LogH4 q11EdgeS004G015082E2LogH3 q11EdgeS004G015082E2LogH4_exact hBridge32
theorem q11EdgeS004G015082E2LogH2_exact : hsum (q11EdgeS004G015082E2LogY ^ 2) 2 4 = q11EdgeS004G015082E2LogH2 := by
  have hBridge1 : q11EdgeS004G015082E2LogY = N3.frac (75727767365) (2274751022917) := rfl
  have hInt2 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75727767365 : Int) * (75727767365 : Int) * (5174492216261937859188889 : Int) = (5734694750087559043225 : Int) * 2274751022917 * 2274751022917 := rfl
  have hBridge6 : (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) = N3.frac (5734694750087559043225) (5174492216261937859188889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E2LogY ^ 2) = (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) := pow_two q11EdgeS004G015082E2LogY
  have hBridge8 : (q11EdgeS004G015082E2LogY ^ 2) = N3.frac (5734694750087559043225) (5174492216261937859188889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082E2LogH2 = N3.frac (96090488980460930321340829159844441554391219159822429714937267066571476906592) (480072084308211051058661123175389157303266994282930858285350923935481435413585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082E2LogH3 = N3.frac (2653048580050703400808250612041555417101787569598079) (18555331199435679367695321472363586825382355870644453) := rfl
  have hInt19 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18555331199435679367695321472363586825382355870644453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (96014416861642210211732224635077831460653398856586171657070184787096287082717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5734694750087559043225 : Int) * (2653048580050703400808250612041555417101787569598079 : Int) * (96014416861642210211732224635077831460653398856586171657070184787096287082717 : Int) = (15214423763744021921720904953322018747564060647251611573416455895037964775 : Int) * 5174492216261937859188889 * 18555331199435679367695321472363586825382355870644453 := rfl
  have hBridge23 : ((q11EdgeS004G015082E2LogY ^ 2) * q11EdgeS004G015082E2LogH3) = N3.frac (15214423763744021921720904953322018747564060647251611573416455895037964775) (96014416861642210211732224635077831460653398856586171657070184787096287082717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96014416861642210211732224635077831460653398856586171657070184787096287082717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (480072084308211051058661123175389157303266994282930858285350923935481435413585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 96014416861642210211732224635077831460653398856586171657070184787096287082717 + (15214423763744021921720904953322018747564060647251611573416455895037964775 : Int) * 5) * (480072084308211051058661123175389157303266994282930858285350923935481435413585 : Int) = (96090488980460930321340829159844441554391219159822429714937267066571476906592 : Int) * 5 * 96014416861642210211732224635077831460653398856586171657070184787096287082717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082E2LogY ^ 2) * q11EdgeS004G015082E2LogH3)) = N3.frac (96090488980460930321340829159844441554391219159822429714937267066571476906592) (480072084308211051058661123175389157303266994282930858285350923935481435413585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (480072084308211051058661123175389157303266994282930858285350923935481435413585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (480072084308211051058661123175389157303266994282930858285350923935481435413585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (96090488980460930321340829159844441554391219159822429714937267066571476906592 : Int) * 480072084308211051058661123175389157303266994282930858285350923935481435413585 = (96090488980460930321340829159844441554391219159822429714937267066571476906592 : Int) * 480072084308211051058661123175389157303266994282930858285350923935481435413585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082E2LogY ^ 2) * q11EdgeS004G015082E2LogH3)) = q11EdgeS004G015082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082E2LogY ^ 2) 2 3 q11EdgeS004G015082E2LogH3 q11EdgeS004G015082E2LogH2 q11EdgeS004G015082E2LogH3_exact hBridge32
theorem q11EdgeS004G015082E2LogH1_exact : hsum (q11EdgeS004G015082E2LogY ^ 2) 1 5 = q11EdgeS004G015082E2LogH1 := by
  have hBridge1 : q11EdgeS004G015082E2LogY = N3.frac (75727767365) (2274751022917) := rfl
  have hInt2 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75727767365 : Int) * (75727767365 : Int) * (5174492216261937859188889 : Int) = (5734694750087559043225 : Int) * 2274751022917 * 2274751022917 := rfl
  have hBridge6 : (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) = N3.frac (5734694750087559043225) (5174492216261937859188889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E2LogY ^ 2) = (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) := pow_two q11EdgeS004G015082E2LogY
  have hBridge8 : (q11EdgeS004G015082E2LogY ^ 2) = N3.frac (5734694750087559043225) (5174492216261937859188889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082E2LogH1 = N3.frac (165718827491036777988745157194158237529657854100640872710809121435130718861815300613544229093533198311) (496825852699496576521652235204041490494214154307610056117088082255992506546019167030418077453670331413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082E2LogH2 = N3.frac (96090488980460930321340829159844441554391219159822429714937267066571476906592) (480072084308211051058661123175389157303266994282930858285350923935481435413585) := rfl
  have hInt19 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (480072084308211051058661123175389157303266994282930858285350923935481435413585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (496825852699496576521652235204041490494214154307610056117088082255992506546019167030418077453670331413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5734694750087559043225 : Int) * (96090488980460930321340829159844441554391219159822429714937267066571476906592 : Int) * (496825852699496576521652235204041490494214154307610056117088082255992506546019167030418077453670331413 : Int) = (110209924537919148194412126144407364919802664770854005113094016466550013142244936738203275643087840 : Int) * 5174492216261937859188889 * 480072084308211051058661123175389157303266994282930858285350923935481435413585 := rfl
  have hBridge23 : ((q11EdgeS004G015082E2LogY ^ 2) * q11EdgeS004G015082E2LogH2) = N3.frac (110209924537919148194412126144407364919802664770854005113094016466550013142244936738203275643087840) (496825852699496576521652235204041490494214154307610056117088082255992506546019167030418077453670331413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (496825852699496576521652235204041490494214154307610056117088082255992506546019167030418077453670331413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (496825852699496576521652235204041490494214154307610056117088082255992506546019167030418077453670331413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 496825852699496576521652235204041490494214154307610056117088082255992506546019167030418077453670331413 + (110209924537919148194412126144407364919802664770854005113094016466550013142244936738203275643087840 : Int) * 3) * (496825852699496576521652235204041490494214154307610056117088082255992506546019167030418077453670331413 : Int) = (165718827491036777988745157194158237529657854100640872710809121435130718861815300613544229093533198311 : Int) * 3 * 496825852699496576521652235204041490494214154307610056117088082255992506546019167030418077453670331413 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082E2LogY ^ 2) * q11EdgeS004G015082E2LogH2)) = N3.frac (165718827491036777988745157194158237529657854100640872710809121435130718861815300613544229093533198311) (496825852699496576521652235204041490494214154307610056117088082255992506546019167030418077453670331413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (496825852699496576521652235204041490494214154307610056117088082255992506546019167030418077453670331413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (496825852699496576521652235204041490494214154307610056117088082255992506546019167030418077453670331413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (165718827491036777988745157194158237529657854100640872710809121435130718861815300613544229093533198311 : Int) * 496825852699496576521652235204041490494214154307610056117088082255992506546019167030418077453670331413 = (165718827491036777988745157194158237529657854100640872710809121435130718861815300613544229093533198311 : Int) * 496825852699496576521652235204041490494214154307610056117088082255992506546019167030418077453670331413 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082E2LogY ^ 2) * q11EdgeS004G015082E2LogH2)) = q11EdgeS004G015082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082E2LogY ^ 2) 1 4 q11EdgeS004G015082E2LogH2 q11EdgeS004G015082E2LogH1 q11EdgeS004G015082E2LogH2_exact hBridge32
theorem q11EdgeS004G015082E2LogH0_exact : hsum (q11EdgeS004G015082E2LogY ^ 2) 0 6 = q11EdgeS004G015082E2LogH0 := by
  have hBridge1 : q11EdgeS004G015082E2LogY = N3.frac (75727767365) (2274751022917) := rfl
  have hInt2 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75727767365 : Int) * (75727767365 : Int) * (5174492216261937859188889 : Int) = (5734694750087559043225 : Int) * 2274751022917 * 2274751022917 := rfl
  have hBridge6 : (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) = N3.frac (5734694750087559043225) (5174492216261937859188889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E2LogY ^ 2) = (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) := pow_two q11EdgeS004G015082E2LogY
  have hBridge8 : (q11EdgeS004G015082E2LogY ^ 2) = N3.frac (5734694750087559043225) (5174492216261937859188889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082E2LogH0 = N3.frac (2571771854521248637040506745064373572019071414310475165819624843213811050004965484504206602041768213830508450285416885343263132) (2570821507631245122575738288644780326777858559724430605505988089119191005947156443439662091163584344051027999742287999997270157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082E2LogH1 = N3.frac (165718827491036777988745157194158237529657854100640872710809121435130718861815300613544229093533198311) (496825852699496576521652235204041490494214154307610056117088082255992506546019167030418077453670331413) := rfl
  have hInt19 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (496825852699496576521652235204041490494214154307610056117088082255992506546019167030418077453670331413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2570821507631245122575738288644780326777858559724430605505988089119191005947156443439662091163584344051027999742287999997270157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5734694750087559043225 : Int) * (165718827491036777988745157194158237529657854100640872710809121435130718861815300613544229093533198311 : Int) * (2570821507631245122575738288644780326777858559724430605505988089119191005947156443439662091163584344051027999742287999997270157 : Int) = (950346890003514464768456419593245241212854586044560313636754094620044057809041064544510878183869779480450543128885345992975 : Int) * 5174492216261937859188889 * 496825852699496576521652235204041490494214154307610056117088082255992506546019167030418077453670331413 := rfl
  have hBridge23 : ((q11EdgeS004G015082E2LogY ^ 2) * q11EdgeS004G015082E2LogH1) = N3.frac (950346890003514464768456419593245241212854586044560313636754094620044057809041064544510878183869779480450543128885345992975) (2570821507631245122575738288644780326777858559724430605505988089119191005947156443439662091163584344051027999742287999997270157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2570821507631245122575738288644780326777858559724430605505988089119191005947156443439662091163584344051027999742287999997270157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2570821507631245122575738288644780326777858559724430605505988089119191005947156443439662091163584344051027999742287999997270157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2570821507631245122575738288644780326777858559724430605505988089119191005947156443439662091163584344051027999742287999997270157 + (950346890003514464768456419593245241212854586044560313636754094620044057809041064544510878183869779480450543128885345992975 : Int) * 1) * (2570821507631245122575738288644780326777858559724430605505988089119191005947156443439662091163584344051027999742287999997270157 : Int) = (2571771854521248637040506745064373572019071414310475165819624843213811050004965484504206602041768213830508450285416885343263132 : Int) * 1 * 2570821507631245122575738288644780326777858559724430605505988089119191005947156443439662091163584344051027999742287999997270157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082E2LogY ^ 2) * q11EdgeS004G015082E2LogH1)) = N3.frac (2571771854521248637040506745064373572019071414310475165819624843213811050004965484504206602041768213830508450285416885343263132) (2570821507631245122575738288644780326777858559724430605505988089119191005947156443439662091163584344051027999742287999997270157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2570821507631245122575738288644780326777858559724430605505988089119191005947156443439662091163584344051027999742287999997270157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2570821507631245122575738288644780326777858559724430605505988089119191005947156443439662091163584344051027999742287999997270157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2571771854521248637040506745064373572019071414310475165819624843213811050004965484504206602041768213830508450285416885343263132 : Int) * 2570821507631245122575738288644780326777858559724430605505988089119191005947156443439662091163584344051027999742287999997270157 = (2571771854521248637040506745064373572019071414310475165819624843213811050004965484504206602041768213830508450285416885343263132 : Int) * 2570821507631245122575738288644780326777858559724430605505988089119191005947156443439662091163584344051027999742287999997270157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082E2LogY ^ 2) * q11EdgeS004G015082E2LogH1)) = q11EdgeS004G015082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082E2LogY ^ 2) 0 5 q11EdgeS004G015082E2LogH1 q11EdgeS004G015082E2LogH0 q11EdgeS004G015082E2LogH1_exact hBridge32
theorem q11EdgeS004G015082E2LogP0_exact : (q11EdgeS004G015082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G015082E2LogP0 := by
  have hBridge1 : q11EdgeS004G015082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G015082E2LogP1_exact : (q11EdgeS004G015082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G015082E2LogP1 := by
  have hBridge1 : q11EdgeS004G015082E2LogP1 = N3.frac (5734694750087559043225) (5174492216261937859188889) := rfl
  have hBridge2 : q11EdgeS004G015082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082E2LogY = N3.frac (75727767365) (2274751022917) := rfl
  have hInt4 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (75727767365 : Int) * (75727767365 : Int) * (5174492216261937859188889 : Int) = (5734694750087559043225 : Int) * 2274751022917 * 2274751022917 := rfl
  have hBridge8 : (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) = N3.frac (5734694750087559043225) (5174492216261937859188889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E2LogY ^ 2) = (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) := pow_two q11EdgeS004G015082E2LogY
  have hBridge10 : (q11EdgeS004G015082E2LogY ^ 2) = N3.frac (5734694750087559043225) (5174492216261937859188889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5734694750087559043225 : Int) * (5174492216261937859188889 : Int) = (5734694750087559043225 : Int) * 1 * 5174492216261937859188889 := rfl
  have hBridge15 : (q11EdgeS004G015082E2LogP0 * (q11EdgeS004G015082E2LogY ^ 2)) = N3.frac (5734694750087559043225) (5174492216261937859188889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5734694750087559043225 : Int) * 5174492216261937859188889 = (5734694750087559043225 : Int) * 5174492216261937859188889 := rfl
  have hBridge19 : (q11EdgeS004G015082E2LogP0 * (q11EdgeS004G015082E2LogY ^ 2)) = q11EdgeS004G015082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E2LogY ^ 2) 0 q11EdgeS004G015082E2LogP0 q11EdgeS004G015082E2LogP1 q11EdgeS004G015082E2LogP0_exact hBridge19
theorem q11EdgeS004G015082E2LogP2_exact : (q11EdgeS004G015082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G015082E2LogP2 := by
  have hBridge1 : q11EdgeS004G015082E2LogP2 = N3.frac (32886723876681811271002527723550477418400625) (26775369696155381482965831850452506241532981054321) := rfl
  have hBridge2 : q11EdgeS004G015082E2LogP1 = N3.frac (5734694750087559043225) (5174492216261937859188889) := rfl
  have hBridge3 : q11EdgeS004G015082E2LogY = N3.frac (75727767365) (2274751022917) := rfl
  have hInt4 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (75727767365 : Int) * (75727767365 : Int) * (5174492216261937859188889 : Int) = (5734694750087559043225 : Int) * 2274751022917 * 2274751022917 := rfl
  have hBridge8 : (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) = N3.frac (5734694750087559043225) (5174492216261937859188889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E2LogY ^ 2) = (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) := pow_two q11EdgeS004G015082E2LogY
  have hBridge10 : (q11EdgeS004G015082E2LogY ^ 2) = N3.frac (5734694750087559043225) (5174492216261937859188889) := hBridge9.trans hBridge8
  have hInt11 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26775369696155381482965831850452506241532981054321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5734694750087559043225 : Int) * (5734694750087559043225 : Int) * (26775369696155381482965831850452506241532981054321 : Int) = (32886723876681811271002527723550477418400625 : Int) * 5174492216261937859188889 * 5174492216261937859188889 := rfl
  have hBridge15 : (q11EdgeS004G015082E2LogP1 * (q11EdgeS004G015082E2LogY ^ 2)) = N3.frac (32886723876681811271002527723550477418400625) (26775369696155381482965831850452506241532981054321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26775369696155381482965831850452506241532981054321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26775369696155381482965831850452506241532981054321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32886723876681811271002527723550477418400625 : Int) * 26775369696155381482965831850452506241532981054321 = (32886723876681811271002527723550477418400625 : Int) * 26775369696155381482965831850452506241532981054321 := rfl
  have hBridge19 : (q11EdgeS004G015082E2LogP1 * (q11EdgeS004G015082E2LogY ^ 2)) = q11EdgeS004G015082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E2LogY ^ 2) 1 q11EdgeS004G015082E2LogP1 q11EdgeS004G015082E2LogP2 q11EdgeS004G015082E2LogP1_exact hBridge19
theorem q11EdgeS004G015082E2LogP3_exact : (q11EdgeS004G015082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G015082E2LogP3 := by
  have hBridge1 : q11EdgeS004G015082E2LogP3 = N3.frac (188595322763186360593756045255623376725326234686965876734742015625) (138548942080291789627319227467644778442501297051350897052049328697108639369) := rfl
  have hBridge2 : q11EdgeS004G015082E2LogP2 = N3.frac (32886723876681811271002527723550477418400625) (26775369696155381482965831850452506241532981054321) := rfl
  have hBridge3 : q11EdgeS004G015082E2LogY = N3.frac (75727767365) (2274751022917) := rfl
  have hInt4 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (75727767365 : Int) * (75727767365 : Int) * (5174492216261937859188889 : Int) = (5734694750087559043225 : Int) * 2274751022917 * 2274751022917 := rfl
  have hBridge8 : (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) = N3.frac (5734694750087559043225) (5174492216261937859188889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E2LogY ^ 2) = (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) := pow_two q11EdgeS004G015082E2LogY
  have hBridge10 : (q11EdgeS004G015082E2LogY ^ 2) = N3.frac (5734694750087559043225) (5174492216261937859188889) := hBridge9.trans hBridge8
  have hInt11 : (26775369696155381482965831850452506241532981054321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138548942080291789627319227467644778442501297051350897052049328697108639369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32886723876681811271002527723550477418400625 : Int) * (5734694750087559043225 : Int) * (138548942080291789627319227467644778442501297051350897052049328697108639369 : Int) = (188595322763186360593756045255623376725326234686965876734742015625 : Int) * 26775369696155381482965831850452506241532981054321 * 5174492216261937859188889 := rfl
  have hBridge15 : (q11EdgeS004G015082E2LogP2 * (q11EdgeS004G015082E2LogY ^ 2)) = N3.frac (188595322763186360593756045255623376725326234686965876734742015625) (138548942080291789627319227467644778442501297051350897052049328697108639369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138548942080291789627319227467644778442501297051350897052049328697108639369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138548942080291789627319227467644778442501297051350897052049328697108639369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188595322763186360593756045255623376725326234686965876734742015625 : Int) * 138548942080291789627319227467644778442501297051350897052049328697108639369 = (188595322763186360593756045255623376725326234686965876734742015625 : Int) * 138548942080291789627319227467644778442501297051350897052049328697108639369 := rfl
  have hBridge19 : (q11EdgeS004G015082E2LogP2 * (q11EdgeS004G015082E2LogY ^ 2)) = q11EdgeS004G015082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E2LogY ^ 2) 2 q11EdgeS004G015082E2LogP2 q11EdgeS004G015082E2LogP3 q11EdgeS004G015082E2LogP2_exact hBridge19
theorem q11EdgeS004G015082E2LogP4_exact : (q11EdgeS004G015082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G015082E2LogP4 := by
  have hBridge1 : q11EdgeS004G015082E2LogP4 = N3.frac (1081536607341113541386474336494144908715642733513624405475054719154222766755333000390625) (716920422365795925716669892069323940107091131757013067990026092721489908435814093838987124752771041) := rfl
  have hBridge2 : q11EdgeS004G015082E2LogP3 = N3.frac (188595322763186360593756045255623376725326234686965876734742015625) (138548942080291789627319227467644778442501297051350897052049328697108639369) := rfl
  have hBridge3 : q11EdgeS004G015082E2LogY = N3.frac (75727767365) (2274751022917) := rfl
  have hInt4 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (75727767365 : Int) * (75727767365 : Int) * (5174492216261937859188889 : Int) = (5734694750087559043225 : Int) * 2274751022917 * 2274751022917 := rfl
  have hBridge8 : (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) = N3.frac (5734694750087559043225) (5174492216261937859188889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E2LogY ^ 2) = (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) := pow_two q11EdgeS004G015082E2LogY
  have hBridge10 : (q11EdgeS004G015082E2LogY ^ 2) = N3.frac (5734694750087559043225) (5174492216261937859188889) := hBridge9.trans hBridge8
  have hInt11 : (138548942080291789627319227467644778442501297051350897052049328697108639369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (716920422365795925716669892069323940107091131757013067990026092721489908435814093838987124752771041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (188595322763186360593756045255623376725326234686965876734742015625 : Int) * (5734694750087559043225 : Int) * (716920422365795925716669892069323940107091131757013067990026092721489908435814093838987124752771041 : Int) = (1081536607341113541386474336494144908715642733513624405475054719154222766755333000390625 : Int) * 138548942080291789627319227467644778442501297051350897052049328697108639369 * 5174492216261937859188889 := rfl
  have hBridge15 : (q11EdgeS004G015082E2LogP3 * (q11EdgeS004G015082E2LogY ^ 2)) = N3.frac (1081536607341113541386474336494144908715642733513624405475054719154222766755333000390625) (716920422365795925716669892069323940107091131757013067990026092721489908435814093838987124752771041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (716920422365795925716669892069323940107091131757013067990026092721489908435814093838987124752771041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (716920422365795925716669892069323940107091131757013067990026092721489908435814093838987124752771041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1081536607341113541386474336494144908715642733513624405475054719154222766755333000390625 : Int) * 716920422365795925716669892069323940107091131757013067990026092721489908435814093838987124752771041 = (1081536607341113541386474336494144908715642733513624405475054719154222766755333000390625 : Int) * 716920422365795925716669892069323940107091131757013067990026092721489908435814093838987124752771041 := rfl
  have hBridge19 : (q11EdgeS004G015082E2LogP3 * (q11EdgeS004G015082E2LogY ^ 2)) = q11EdgeS004G015082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E2LogY ^ 2) 3 q11EdgeS004G015082E2LogP3 q11EdgeS004G015082E2LogP4 q11EdgeS004G015082E2LogP3_exact hBridge19
theorem q11EdgeS004G015082E2LogP5_exact : (q11EdgeS004G015082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G015082E2LogP5 := by
  have hBridge1 : q11EdgeS004G015082E2LogP5 = N3.frac (6202282304146593595494522511392597346610269655777877572887044149341850983655947518517474431899221676259765625) (3709699145211031922908713259227677239217689119371472735217876030475023096604843352726785124334176542642176045804167388163449) := rfl
  have hBridge2 : q11EdgeS004G015082E2LogP4 = N3.frac (1081536607341113541386474336494144908715642733513624405475054719154222766755333000390625) (716920422365795925716669892069323940107091131757013067990026092721489908435814093838987124752771041) := rfl
  have hBridge3 : q11EdgeS004G015082E2LogY = N3.frac (75727767365) (2274751022917) := rfl
  have hInt4 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (75727767365 : Int) * (75727767365 : Int) * (5174492216261937859188889 : Int) = (5734694750087559043225 : Int) * 2274751022917 * 2274751022917 := rfl
  have hBridge8 : (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) = N3.frac (5734694750087559043225) (5174492216261937859188889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E2LogY ^ 2) = (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) := pow_two q11EdgeS004G015082E2LogY
  have hBridge10 : (q11EdgeS004G015082E2LogY ^ 2) = N3.frac (5734694750087559043225) (5174492216261937859188889) := hBridge9.trans hBridge8
  have hInt11 : (716920422365795925716669892069323940107091131757013067990026092721489908435814093838987124752771041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3709699145211031922908713259227677239217689119371472735217876030475023096604843352726785124334176542642176045804167388163449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1081536607341113541386474336494144908715642733513624405475054719154222766755333000390625 : Int) * (5734694750087559043225 : Int) * (3709699145211031922908713259227677239217689119371472735217876030475023096604843352726785124334176542642176045804167388163449 : Int) = (6202282304146593595494522511392597346610269655777877572887044149341850983655947518517474431899221676259765625 : Int) * 716920422365795925716669892069323940107091131757013067990026092721489908435814093838987124752771041 * 5174492216261937859188889 := rfl
  have hBridge15 : (q11EdgeS004G015082E2LogP4 * (q11EdgeS004G015082E2LogY ^ 2)) = N3.frac (6202282304146593595494522511392597346610269655777877572887044149341850983655947518517474431899221676259765625) (3709699145211031922908713259227677239217689119371472735217876030475023096604843352726785124334176542642176045804167388163449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3709699145211031922908713259227677239217689119371472735217876030475023096604843352726785124334176542642176045804167388163449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3709699145211031922908713259227677239217689119371472735217876030475023096604843352726785124334176542642176045804167388163449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6202282304146593595494522511392597346610269655777877572887044149341850983655947518517474431899221676259765625 : Int) * 3709699145211031922908713259227677239217689119371472735217876030475023096604843352726785124334176542642176045804167388163449 = (6202282304146593595494522511392597346610269655777877572887044149341850983655947518517474431899221676259765625 : Int) * 3709699145211031922908713259227677239217689119371472735217876030475023096604843352726785124334176542642176045804167388163449 := rfl
  have hBridge19 : (q11EdgeS004G015082E2LogP4 * (q11EdgeS004G015082E2LogY ^ 2)) = q11EdgeS004G015082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E2LogY ^ 2) 4 q11EdgeS004G015082E2LogP4 q11EdgeS004G015082E2LogP5 q11EdgeS004G015082E2LogP4_exact hBridge19
theorem q11EdgeS004G015082E2LogP6_exact : (q11EdgeS004G015082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G015082E2LogP6 := by
  have hBridge1 : q11EdgeS004G015082E2LogP6 = N3.frac (35568195768150439426828486085204356254295603677090570591397235479652103577968804526297128285173902107633573835513454524687744140625) (19195809351568049014750078005356734058545615986101549529735477657754788255234593645004711475110016866146084741773395679914984916262043146898496718161) := rfl
  have hBridge2 : q11EdgeS004G015082E2LogP5 = N3.frac (6202282304146593595494522511392597346610269655777877572887044149341850983655947518517474431899221676259765625) (3709699145211031922908713259227677239217689119371472735217876030475023096604843352726785124334176542642176045804167388163449) := rfl
  have hBridge3 : q11EdgeS004G015082E2LogY = N3.frac (75727767365) (2274751022917) := rfl
  have hInt4 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (75727767365 : Int) * (75727767365 : Int) * (5174492216261937859188889 : Int) = (5734694750087559043225 : Int) * 2274751022917 * 2274751022917 := rfl
  have hBridge8 : (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) = N3.frac (5734694750087559043225) (5174492216261937859188889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E2LogY ^ 2) = (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) := pow_two q11EdgeS004G015082E2LogY
  have hBridge10 : (q11EdgeS004G015082E2LogY ^ 2) = N3.frac (5734694750087559043225) (5174492216261937859188889) := hBridge9.trans hBridge8
  have hInt11 : (3709699145211031922908713259227677239217689119371472735217876030475023096604843352726785124334176542642176045804167388163449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19195809351568049014750078005356734058545615986101549529735477657754788255234593645004711475110016866146084741773395679914984916262043146898496718161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6202282304146593595494522511392597346610269655777877572887044149341850983655947518517474431899221676259765625 : Int) * (5734694750087559043225 : Int) * (19195809351568049014750078005356734058545615986101549529735477657754788255234593645004711475110016866146084741773395679914984916262043146898496718161 : Int) = (35568195768150439426828486085204356254295603677090570591397235479652103577968804526297128285173902107633573835513454524687744140625 : Int) * 3709699145211031922908713259227677239217689119371472735217876030475023096604843352726785124334176542642176045804167388163449 * 5174492216261937859188889 := rfl
  have hBridge15 : (q11EdgeS004G015082E2LogP5 * (q11EdgeS004G015082E2LogY ^ 2)) = N3.frac (35568195768150439426828486085204356254295603677090570591397235479652103577968804526297128285173902107633573835513454524687744140625) (19195809351568049014750078005356734058545615986101549529735477657754788255234593645004711475110016866146084741773395679914984916262043146898496718161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19195809351568049014750078005356734058545615986101549529735477657754788255234593645004711475110016866146084741773395679914984916262043146898496718161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19195809351568049014750078005356734058545615986101549529735477657754788255234593645004711475110016866146084741773395679914984916262043146898496718161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35568195768150439426828486085204356254295603677090570591397235479652103577968804526297128285173902107633573835513454524687744140625 : Int) * 19195809351568049014750078005356734058545615986101549529735477657754788255234593645004711475110016866146084741773395679914984916262043146898496718161 = (35568195768150439426828486085204356254295603677090570591397235479652103577968804526297128285173902107633573835513454524687744140625 : Int) * 19195809351568049014750078005356734058545615986101549529735477657754788255234593645004711475110016866146084741773395679914984916262043146898496718161 := rfl
  have hBridge19 : (q11EdgeS004G015082E2LogP5 * (q11EdgeS004G015082E2LogY ^ 2)) = q11EdgeS004G015082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E2LogY ^ 2) 5 q11EdgeS004G015082E2LogP5 q11EdgeS004G015082E2LogP6 q11EdgeS004G015082E2LogP5_exact hBridge19
def q11EdgeS004G015082E2LogPositive : QI := ⟨((-344444788089 : Rat) / 549755813888), ((-43055598511 : Rat) / 68719476736)⟩
theorem q11EdgeS004G015082E2LogPositive_exact : logPos q11EdgeS004G015082E2LogArgument q11EdgeS004G015082E2LogK = q11EdgeS004G015082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G015082E2LogArgument q11EdgeS004G015082E2LogK q11EdgeS004G015082E2LogDown q11EdgeS004G015082E2LogUp q11EdgeS004G015082E2LogY q11EdgeS004G015082E2LogH0 q11EdgeS004G015082E2LogP6 q11EdgeS004G015082E2LogPositive
    q11EdgeS004G015082E2LogDown_exact q11EdgeS004G015082E2LogUp_exact q11EdgeS004G015082E2LogY_exact q11EdgeS004G015082E2LogH0_exact q11EdgeS004G015082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082E2LogDown = N3.frac (1175239395141) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G015082E2LogUp = N3.frac (587619697571) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G015082E2LogY = N3.frac (75727767365) (2274751022917) := rfl
  have hBridge7 : q11EdgeS004G015082E2LogH0 = N3.frac (2571771854521248637040506745064373572019071414310475165819624843213811050004965484504206602041768213830508450285416885343263132) (2570821507631245122575738288644780326777858559724430605505988089119191005947156443439662091163584344051027999742287999997270157) := rfl
  have hBridge8 : q11EdgeS004G015082E2LogP6 = N3.frac (35568195768150439426828486085204356254295603677090570591397235479652103577968804526297128285173902107633573835513454524687744140625) (19195809351568049014750078005356734058545615986101549529735477657754788255234593645004711475110016866146084741773395679914984916262043146898496718161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1175239395141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1175239395140 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G015082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2274751022917 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2274751022916 rfl
  have hInt15 : (0 : Int) * 2274751022917 ≤ (75727767365 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75727767365 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G015082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2570821507631245122575738288644780326777858559724430605505988089119191005947156443439662091163584344051027999742287999997270157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5847978854221198964209527721901197053990691285359892857510128098092697898313800350161798995843190793410282406059178040375804382843347187969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75727767365 : Int) * (2571771854521248637040506745064373572019071414310475165819624843213811050004965484504206602041768213830508450285416885343263132 : Int) * (5847978854221198964209527721901197053990691285359892857510128098092697898313800350161798995843190793410282406059178040375804382843347187969 : Int) = (194754540715039740235126816871948243811314313406225195239798349678470082149842408305389069923316157310208319462880717745317508630077287180 : Int) * 2274751022917 * 2570821507631245122575738288644780326777858559724430605505988089119191005947156443439662091163584344051027999742287999997270157 := rfl
  have hBridge21 : (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogH0) = N3.frac (194754540715039740235126816871948243811314313406225195239798349678470082149842408305389069923316157310208319462880717745317508630077287180) (5847978854221198964209527721901197053990691285359892857510128098092697898313800350161798995843190793410282406059178040375804382843347187969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5847978854221198964209527721901197053990691285359892857510128098092697898313800350161798995843190793410282406059178040375804382843347187969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5847978854221198964209527721901197053990691285359892857510128098092697898313800350161798995843190793410282406059178040375804382843347187969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (194754540715039740235126816871948243811314313406225195239798349678470082149842408305389069923316157310208319462880717745317508630077287180 : Int) * (5847978854221198964209527721901197053990691285359892857510128098092697898313800350161798995843190793410282406059178040375804382843347187969 : Int) = (389509081430079480470253633743896487622628626812450390479596699356940164299684816610778139846632314620416638925761435490635017260154574360 : Int) * 1 * 5847978854221198964209527721901197053990691285359892857510128098092697898313800350161798995843190793410282406059178040375804382843347187969 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogH0)) = N3.frac (389509081430079480470253633743896487622628626812450390479596699356940164299684816610778139846632314620416638925761435490635017260154574360) (5847978854221198964209527721901197053990691285359892857510128098092697898313800350161798995843190793410282406059178040375804382843347187969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19195809351568049014750078005356734058545615986101549529735477657754788255234593645004711475110016866146084741773395679914984916262043146898496718161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (43665686958199133974236733963790773805170972929690367447804518110403303821149629573779294995290958851378928933903597623503200649863708236427745105606302201095637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75727767365 : Int) * (35568195768150439426828486085204356254295603677090570591397235479652103577968804526297128285173902107633573835513454524687744140625 : Int) * (43665686958199133974236733963790773805170972929690367447804518110403303821149629573779294995290958851378928933903597623503200649863708236427745105606302201095637 : Int) = (2693500054723273953237391534015495058909880257200953309780440318707218690885305768394587955647210637376158470079313659573060137547891845703125 : Int) * 2274751022917 * 19195809351568049014750078005356734058545615986101549529735477657754788255234593645004711475110016866146084741773395679914984916262043146898496718161 := rfl
  have hBridge31 : (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogP6) = N3.frac (2693500054723273953237391534015495058909880257200953309780440318707218690885305768394587955647210637376158470079313659573060137547891845703125) (43665686958199133974236733963790773805170972929690367447804518110403303821149629573779294995290958851378928933903597623503200649863708236427745105606302201095637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2274751022917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (75727767365 : Int) * (75727767365 : Int) * (5174492216261937859188889 : Int) = (5734694750087559043225 : Int) * 2274751022917 * 2274751022917 := rfl
  have hBridge36 : (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) = N3.frac (5734694750087559043225) (5174492216261937859188889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G015082E2LogY ^ 2) = (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogY) := pow_two q11EdgeS004G015082E2LogY
  have hBridge38 : (q11EdgeS004G015082E2LogY ^ 2) = N3.frac (5734694750087559043225) (5174492216261937859188889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5174492216261937859188889 - (5734694750087559043225 : Int) * 1) * (5174492216261937859188889 : Int) = (5168757521511850300145664 : Int) * 1 * 5174492216261937859188889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G015082E2LogY ^ 2)) = N3.frac (5168757521511850300145664) (5174492216261937859188889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (43665686958199133974236733963790773805170972929690367447804518110403303821149629573779294995290958851378928933903597623503200649863708236427745105606302201095637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5174492216261937859188889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (43617293922652344120741736191120377265445150900029395235643582630829924632516422690235346431003092970916823484195015993691064999079777545168762980718012071411712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5168757521511850300145664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2693500054723273953237391534015495058909880257200953309780440318707218690885305768394587955647210637376158470079313659573060137547891845703125 : Int) * 5174492216261937859188889 * (43617293922652344120741736191120377265445150900029395235643582630829924632516422690235346431003092970916823484195015993691064999079777545168762980718012071411712 : Int) = (2693500054723273953237391534015495058909880257200953309780440318707218690885305768394587955647210637376158470079313659573060137547891845703125 : Int) * 43665686958199133974236733963790773805170972929690367447804518110403303821149629573779294995290958851378928933903597623503200649863708236427745105606302201095637 * (5168757521511850300145664 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogP6) / ((1 : Rat) - (q11EdgeS004G015082E2LogY ^ 2))) = N3.frac (2693500054723273953237391534015495058909880257200953309780440318707218690885305768394587955647210637376158470079313659573060137547891845703125) (43617293922652344120741736191120377265445150900029395235643582630829924632516422690235346431003092970916823484195015993691064999079777545168762980718012071411712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43617293922652344120741736191120377265445150900029395235643582630829924632516422690235346431003092970916823484195015993691064999079777545168762980718012071411712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (21808646961326172060370868095560188632722575450014697617821791315414962316258211345117673215501546485458411742097507996845532499539888772584381490359006035705856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2693500054723273953237391534015495058909880257200953309780440318707218690885305768394587955647210637376158470079313659573060137547891845703125 : Int) * (21808646961326172060370868095560188632722575450014697617821791315414962316258211345117673215501546485458411742097507996845532499539888772584381490359006035705856 : Int) = (2693500054723273953237391534015495058909880257200953309780440318707218690885305768394587955647210637376158470079313659573060137547891845703125 : Int) * 1 * 43617293922652344120741736191120377265445150900029395235643582630829924632516422690235346431003092970916823484195015993691064999079777545168762980718012071411712 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogP6) / ((1 : Rat) - (q11EdgeS004G015082E2LogY ^ 2)))) = N3.frac (2693500054723273953237391534015495058909880257200953309780440318707218690885305768394587955647210637376158470079313659573060137547891845703125) (21808646961326172060370868095560188632722575450014697617821791315414962316258211345117673215501546485458411742097507996845532499539888772584381490359006035705856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS004G015082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G015082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS004G015082E2LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge65 : (q11EdgeS004G015082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((587619697571 : Int) * 1099511627776 - (1175239395141 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G015082E2LogUp - q11EdgeS004G015082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1175239395141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1175239395141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1175239395141 : Int) = (1 : Int) * 1099511627776 * (1175239395141 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G015082E2LogUp - q11EdgeS004G015082E2LogDown) / q11EdgeS004G015082E2LogDown) = N3.frac (1) (1175239395141) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5847978854221198964209527721901197053990691285359892857510128098092697898313800350161798995843190793410282406059178040375804382843347187969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (21808646961326172060370868095560188632722575450014697617821791315414962316258211345117673215501546485458411742097507996845532499539888772584381490359006035705856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (719685349723763677992238647153486224879844989850485021388119113408693756436520974388883216111551034020127587489217763895902572484816329495284589181847199178293248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((389509081430079480470253633743896487622628626812450390479596699356940164299684816610778139846632314620416638925761435490635017260154574360 : Int) * 21808646961326172060370868095560188632722575450014697617821791315414962316258211345117673215501546485458411742097507996845532499539888772584381490359006035705856 - (2693500054723273953237391534015495058909880257200953309780440318707218690885305768394587955647210637376158470079313659573060137547891845703125 : Int) * 5847978854221198964209527721901197053990691285359892857510128098092697898313800350161798995843190793410282406059178040375804382843347187969) * (719685349723763677992238647153486224879844989850485021388119113408693756436520974388883216111551034020127587489217763895902572484816329495284589181847199178293248 : Int) = (47935190341402263971777454102020505238310548193941398761364560780132060441403831329815057852568043594327403506305031647062654018482246004570608738222461089881995 : Int) * 5847978854221198964209527721901197053990691285359892857510128098092697898313800350161798995843190793410282406059178040375804382843347187969 * 21808646961326172060370868095560188632722575450014697617821791315414962316258211345117673215501546485458411742097507996845532499539888772584381490359006035705856 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogP6) / ((1 : Rat) - (q11EdgeS004G015082E2LogY ^ 2))))) = N3.frac (47935190341402263971777454102020505238310548193941398761364560780132060441403831329815057852568043594327403506305031647062654018482246004570608738222461089881995) (719685349723763677992238647153486224879844989850485021388119113408693756436520974388883216111551034020127587489217763895902572484816329495284589181847199178293248) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G015082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (719685349723763677992238647153486224879844989850485021388119113408693756436520974388883216111551034020127587489217763895902572484816329495284589181847199178293248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (343172716962701643940085719658606636466906065869562636083659702972742918222675788111154182487273709306777757401093370387984548799904026744501394835399245824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((47935190341402263971777454102020505238310548193941398761364560780132060441403831329815057852568043594327403506305031647062654018482246004570608738222461089881995 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 719685349723763677992238647153486224879844989850485021388119113408693756436520974388883216111551034020127587489217763895902572484816329495284589181847199178293248) * (343172716962701643940085719658606636466906065869562636083659702972742918222675788111154182487273709306777757401093370387984548799904026744501394835399245824000000000000000000000 : Int) = (-215011921267472622036764726429132120603969771616838668899420162697672323771881289109107986843163579448632003569768776044738738154214392039980592859635162960456243742431034136057 : Int) * 719685349723763677992238647153486224879844989850485021388119113408693756436520974388883216111551034020127587489217763895902572484816329495284589181847199178293248 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogP6) / ((1 : Rat) - (q11EdgeS004G015082E2LogY ^ 2))))) + ((q11EdgeS004G015082E2LogK : Rat) * L2.hi)) = N3.frac (-215011921267472622036764726429132120603969771616838668899420162697672323771881289109107986843163579448632003569768776044738738154214392039980592859635162960456243742431034136057) (343172716962701643940085719658606636466906065869562636083659702972742918222675788111154182487273709306777757401093370387984548799904026744501394835399245824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5847978854221198964209527721901197053990691285359892857510128098092697898313800350161798995843190793410282406059178040375804382843347187969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (21808646961326172060370868095560188632722575450014697617821791315414962316258211345117673215501546485458411742097507996845532499539888772584381490359006035705856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (719685349723763677992238647153486224879844989850485021388119113408693756436520974388883216111551034020127587489217763895902572484816329495284589181847199178293248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((389509081430079480470253633743896487622628626812450390479596699356940164299684816610778139846632314620416638925761435490635017260154574360 : Int) * 21808646961326172060370868095560188632722575450014697617821791315414962316258211345117673215501546485458411742097507996845532499539888772584381490359006035705856 + (2693500054723273953237391534015495058909880257200953309780440318707218690885305768394587955647210637376158470079313659573060137547891845703125 : Int) * 5847978854221198964209527721901197053990691285359892857510128098092697898313800350161798995843190793410282406059178040375804382843347187969) * (719685349723763677992238647153486224879844989850485021388119113408693756436520974388883216111551034020127587489217763895902572484816329495284589181847199178293248 : Int) = (47935190341402264149548457713756586151978389438964072649416657755394978886912892364491491450998224308370208579020933713889113043716947536392577816383322906288245 : Int) * 5847978854221198964209527721901197053990691285359892857510128098092697898313800350161798995843190793410282406059178040375804382843347187969 * 21808646961326172060370868095560188632722575450014697617821791315414962316258211345117673215501546485458411742097507996845532499539888772584381490359006035705856 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogP6) / ((1 : Rat) - (q11EdgeS004G015082E2LogY ^ 2))))) = N3.frac (47935190341402264149548457713756586151978389438964072649416657755394978886912892364491491450998224308370208579020933713889113043716947536392577816383322906288245) (719685349723763677992238647153486224879844989850485021388119113408693756436520974388883216111551034020127587489217763895902572484816329495284589181847199178293248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (719685349723763677992238647153486224879844989850485021388119113408693756436520974388883216111551034020127587489217763895902572484816329495284589181847199178293248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1175239395141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (719685349723763677992238647153486224879844989850485021388119113408693756436520974388883216111551034020127587489217763895902572484816329495284589181847199178293248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((47935190341402264149548457713756586151978389438964072649416657755394978886912892364491491450998224308370208579020933713889113043716947536392577816383322906288245 : Int) * 1175239395141 + (1 : Int) * 719685349723763677992238647153486224879844989850485021388119113408693756436520974388883216111551034020127587489217763895902572484816329495284589181847199178293248) * (719685349723763677992238647153486224879844989850485021388119113408693756436520974388883216111551034020127587489217763895902572484816329495284589181847199178293248 : Int) = (47935190342014637554234588940604622627277035364514190814361186661466018598488147342311912474679279393978977052059817194127396915389156539035001031036285518995573 : Int) * 719685349723763677992238647153486224879844989850485021388119113408693756436520974388883216111551034020127587489217763895902572484816329495284589181847199178293248 * 1175239395141 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogP6) / ((1 : Rat) - (q11EdgeS004G015082E2LogY ^ 2))))) + ((q11EdgeS004G015082E2LogUp - q11EdgeS004G015082E2LogDown) / q11EdgeS004G015082E2LogDown)) = N3.frac (47935190342014637554234588940604622627277035364514190814361186661466018598488147342311912474679279393978977052059817194127396915389156539035001031036285518995573) (719685349723763677992238647153486224879844989850485021388119113408693756436520974388883216111551034020127587489217763895902572484816329495284589181847199178293248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G015082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (719685349723763677992238647153486224879844989850485021388119113408693756436520974388883216111551034020127587489217763895902572484816329495284589181847199178293248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (343172716962701643940085719658606636466906065869562636083659702972742918222675788111154182487273709306777757401093370387984548799904026744501394835399245824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((47935190342014637554234588940604622627277035364514190814361186661466018598488147342311912474679279393978977052059817194127396915389156539035001031036285518995573 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 719685349723763677992238647153486224879844989850485021388119113408693756436520974388883216111551034020127587489217763895902572484816329495284589181847199178293248) * (343172716962701643940085719658606636466906065869562636083659702972742918222675788111154182487273709306777757401093370387984548799904026744501394835399245824000000000000000000000 : Int) = (-215011921267180619557604026494979574166249126752886853161754761777193291647136666341704599592955794426830790895691581553788692337603994558844130235419731385344443267700615358983 : Int) * 719685349723763677992238647153486224879844989850485021388119113408693756436520974388883216111551034020127587489217763895902572484816329495284589181847199178293248 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogP6) / ((1 : Rat) - (q11EdgeS004G015082E2LogY ^ 2))))) + ((q11EdgeS004G015082E2LogUp - q11EdgeS004G015082E2LogDown) / q11EdgeS004G015082E2LogDown)) + ((q11EdgeS004G015082E2LogK : Rat) * L2.lo)) = N3.frac (-215011921267180619557604026494979574166249126752886853161754761777193291647136666341704599592955794426830790895691581553788692337603994558844130235419731385344443267700615358983) (343172716962701643940085719658606636466906065869562636083659702972742918222675788111154182487273709306777757401093370387984548799904026744501394835399245824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (343172716962701643940085719658606636466906065869562636083659702972742918222675788111154182487273709306777757401093370387984548799904026744501394835399245824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-688889576178 : Int) * 343172716962701643940085719658606636466906065869562636083659702972742918222675788111154182487273709306777757401093370387984548799904026744501394835399245824000000000000000000000 ≤ (-215011921267472622036764726429132120603969771616838668899420162697672323771881289109107986843163579448632003569768776044738738154214392039980592859635162960456243742431034136057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 244311190591520567773262813467487201891107189114213021797783543884340414802552446780876626024028657471804947494366257793939604729864053541043814977928703809039577644946075680768 rfl
  have hInt114 : (-215011921267472622036764726429132120603969771616838668899420162697672323771881289109107986843163579448632003569768776044738738154214392039980592859635162960456243742431034136057 : Int) * 1099511627776 < ((-688889576178 : Int)+1) * 343172716962701643940085719658606636466906065869562636083659702972742918222675788111154182487273709306777757401093370387984548799904026744501394835399245824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98861526371181076166822906191119434575798876755349614285876159088402503420123341330277556463245051834972809906727112594044944070039973203457579857470542014960422355053924319231 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogP6) / ((1 : Rat) - (q11EdgeS004G015082E2LogY ^ 2))))) + ((q11EdgeS004G015082E2LogK : Rat) * L2.hi))) = N3.frac (-688889576178) 1099511627776 := root129_rdn_cert (-688889576178 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (343172716962701643940085719658606636466906065869562636083659702972742918222675788111154182487273709306777757401093370387984548799904026744501394835399245824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-688889576176 : Int)-1) * 343172716962701643940085719658606636466906065869562636083659702972742918222675788111154182487273709306777757401093370387984548799904026744501394835399245824000000000000000000000 < (-215011921267180619557604026494979574166249126752886853161754761777193291647136666341704599592955794426830790895691581553788692337603994558844130235419731385344443267700615358983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222198594805427626720739442642537006948276108995949545825673186066553563870644806961768747084877942930405063517097463929032369220682301134236186192052807142011882007735086088191 rfl
  have hInt118 : (-215011921267180619557604026494979574166249126752886853161754761777193291647136666341704599592955794426830790895691581553788692337603994558844130235419731385344443267700615358983 : Int) * 1099511627776 ≤ (-688889576176 : Int) * 343172716962701643940085719658606636466906065869562636083659702972742918222675788111154182487273709306777757401093370387984548799904026744501394835399245824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120974122157274017219346277016069629518629956873613090257986516906189354352030981149385435402395766376372693883995906458952179579221725610265208643346438681988117992264913911808 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogP6) / ((1 : Rat) - (q11EdgeS004G015082E2LogY ^ 2))))) + ((q11EdgeS004G015082E2LogUp - q11EdgeS004G015082E2LogDown) / q11EdgeS004G015082E2LogDown)) + ((q11EdgeS004G015082E2LogK : Rat) * L2.lo))) = N3.frac (-688889576176) 1099511627776 := root129_rup_cert (-688889576176 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G015082E2LogPositive.lo = N3.frac (-344444788089) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G015082E2LogPositive.hi = N3.frac (-43055598511) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-688889576178 : Int) * 549755813888 = (-344444788089 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogP6) / ((1 : Rat) - (q11EdgeS004G015082E2LogY ^ 2))))) + ((q11EdgeS004G015082E2LogK : Rat) * L2.hi))) = q11EdgeS004G015082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-688889576176 : Int) * 68719476736 = (-43055598511 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082E2LogY * q11EdgeS004G015082E2LogP6) / ((1 : Rat) - (q11EdgeS004G015082E2LogY ^ 2))))) + ((q11EdgeS004G015082E2LogUp - q11EdgeS004G015082E2LogDown) / q11EdgeS004G015082E2LogDown)) + ((q11EdgeS004G015082E2LogK : Rat) * L2.lo))) = q11EdgeS004G015082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G015082E2LogValue : QI := ⟨((-344444788089 : Rat) / 549755813888), ((-43055598511 : Rat) / 68719476736)⟩
theorem q11EdgeS004G015082E2LogValue_exact : logI q11EdgeS004G015082E2LogArgument = q11EdgeS004G015082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G015082E2LogArgument q11EdgeS004G015082E2LogK q11EdgeS004G015082E2LogPositive q11EdgeS004G015082E2LogValue q11EdgeS004G015082E2LogK_exact q11EdgeS004G015082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082E2LogArgument = N3.frac (16142703462391646763703629651958250401) (30205063298621724447301626660025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30205063298621724447301626660025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30205063298621724447301626660024999999 rfl
  have hInt7 : (0 : Int) * 30205063298621724447301626660025000000 < (16142703462391646763703629651958250401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16142703462391646763703629651958250400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G015082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082E2LogPositive.lo = N3.frac (-344444788089) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G015082E2LogPositive.hi = N3.frac (-43055598511) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G015082E2LogValue.lo = N3.frac (-344444788089) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G015082E2LogValue.hi = N3.frac (-43055598511) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-344444788089 : Int) * 549755813888 = (-344444788089 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G015082E2LogPositive.lo = q11EdgeS004G015082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-43055598511 : Int) * 68719476736 = (-43055598511 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G015082E2LogPositive.hi = q11EdgeS004G015082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G015082E2AtanMagnitude : Rat := ((666085601642676049 : Rat) / 3962200579687500000)
def q11EdgeS004G015082E2AtanReduced : Rat := ((666085601642676049 : Rat) / 3962200579687500000)
def q11EdgeS004G015082E2AtanRatio : Rat := ((-1297858173116795804 : Rat) / 16514887920392676049)
def q11EdgeS004G015082E2AtanDown : Rat := ((-21601874615 : Rat) / 274877906944)
def q11EdgeS004G015082E2AtanUp : Rat := ((-86407498459 : Rat) / 1099511627776)
def q11EdgeS004G015082E2AtanIndex : Nat := 1
theorem q11EdgeS004G015082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G015082E2AtanArgument = q11EdgeS004G015082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G015082E2AtanArgument = N3.frac (666085601642676049) (3962200579687500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt5 : (0 : Int) * 3962200579687500000 ≤ (666085601642676049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 666085601642676049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G015082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G015082E2AtanMagnitude = N3.frac (666085601642676049) (3962200579687500000) := rfl
  have hInt8 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (666085601642676049 : Int) * 3962200579687500000 = (666085601642676049 : Int) * 3962200579687500000 := rfl
  have hBridge11 : q11EdgeS004G015082E2AtanArgument = q11EdgeS004G015082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G015082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G015082E2AtanMagnitude = q11EdgeS004G015082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G015082E2AtanMagnitude = N3.frac (666085601642676049) (3962200579687500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (666085601642676049 : Int) * 1 ≤ (1 : Int) * 3962200579687500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3296114978044823951 rfl
  have hBridge6 : q11EdgeS004G015082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G015082E2AtanReduced = N3.frac (666085601642676049) (3962200579687500000) := rfl
  have hInt8 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (666085601642676049 : Int) * 3962200579687500000 = (666085601642676049 : Int) * 3962200579687500000 := rfl
  have hBridge11 : q11EdgeS004G015082E2AtanMagnitude = q11EdgeS004G015082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G015082E2AtanIndex_exact : atIdx q11EdgeS004G015082E2AtanReduced = q11EdgeS004G015082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G015082E2AtanReduced = N3.frac (666085601642676049) (3962200579687500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt12 : (1 : Int) * 3962200579687500000 ≤ (666085601642676049 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1366484233453908392 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (666085601642676049 : Int) * 8 < (3 : Int) * 3962200579687500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6557916925921091607 rfl
  have hBridge25 : q11EdgeS004G015082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G015082E2AtanIndex]
theorem q11EdgeS004G015082E2AtanRatio_exact : (q11EdgeS004G015082E2AtanReduced - (q11EdgeS004G015082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G015082E2AtanReduced * ((q11EdgeS004G015082E2AtanIndex : Rat) / 4)) = q11EdgeS004G015082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G015082E2AtanReduced = N3.frac (666085601642676049) (3962200579687500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G015082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G015082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G015082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G015082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((666085601642676049 : Int) * 4 - (1 : Int) * 3962200579687500000) * (3962200579687500000 : Int) = (-324464543279198951 : Int) * 3962200579687500000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G015082E2AtanReduced - ((q11EdgeS004G015082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-324464543279198951) (3962200579687500000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15848802318750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (666085601642676049 : Int) * (1 : Int) * (15848802318750000000 : Int) = (666085601642676049 : Int) * 3962200579687500000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G015082E2AtanReduced * ((q11EdgeS004G015082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (666085601642676049) (15848802318750000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15848802318750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15848802318750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 15848802318750000000 + (666085601642676049 : Int) * 1) * (15848802318750000000 : Int) = (16514887920392676049 : Int) * 1 * 15848802318750000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G015082E2AtanReduced * ((q11EdgeS004G015082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (16514887920392676049) (15848802318750000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3962200579687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (15848802318750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16514887920392676049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16514887920392676049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-324464543279198951 : Int) * 15848802318750000000 * (16514887920392676049 : Int) = (-1297858173116795804 : Int) * 3962200579687500000 * (16514887920392676049 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082E2AtanReduced - ((q11EdgeS004G015082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082E2AtanReduced * ((q11EdgeS004G015082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1297858173116795804) (16514887920392676049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G015082E2AtanRatio = N3.frac (-1297858173116795804) (16514887920392676049) := rfl
  have hInt35 : (16514887920392676049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (16514887920392676049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1297858173116795804 : Int) * 16514887920392676049 = (-1297858173116795804 : Int) * 16514887920392676049 := rfl
  have hBridge38 : ((q11EdgeS004G015082E2AtanReduced - ((q11EdgeS004G015082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082E2AtanReduced * ((q11EdgeS004G015082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G015082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G015082E2AtanDown_exact : rdn q11EdgeS004G015082E2AtanRatio = q11EdgeS004G015082E2AtanDown := by
  have hBridge1 : q11EdgeS004G015082E2AtanRatio = N3.frac (-1297858173116795804) (16514887920392676049) := rfl
  have hInt2 : 0 < (16514887920392676049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-86407498460 : Int) * 16514887920392676049 ≤ (-1297858173116795804 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2369000477799732636 rfl
  have hInt4 : (-1297858173116795804 : Int) * 1099511627776 < ((-86407498460 : Int)+1) * 16514887920392676049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14145887442592943412 rfl
  have hBridge5 : (rdn q11EdgeS004G015082E2AtanRatio) = N3.frac (-86407498460) 1099511627776 := root129_rdn_cert (-86407498460 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082E2AtanDown = N3.frac (-21601874615) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-86407498460 : Int) * 274877906944 = (-21601874615 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G015082E2AtanRatio) = q11EdgeS004G015082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G015082E2AtanUp_exact : rup q11EdgeS004G015082E2AtanRatio = q11EdgeS004G015082E2AtanUp := by
  have hBridge1 : q11EdgeS004G015082E2AtanRatio = N3.frac (-1297858173116795804) (16514887920392676049) := rfl
  have hInt2 : 0 < (16514887920392676049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-86407498459 : Int)-1) * 16514887920392676049 < (-1297858173116795804 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2369000477799732635 rfl
  have hInt4 : (-1297858173116795804 : Int) * 1099511627776 ≤ (-86407498459 : Int) * 16514887920392676049 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14145887442592943413 rfl
  have hBridge5 : (rup q11EdgeS004G015082E2AtanRatio) = N3.frac (-86407498459) 1099511627776 := root129_rup_cert (-86407498459 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082E2AtanUp = N3.frac (-86407498459) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-86407498459 : Int) * 1099511627776 = (-86407498459 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G015082E2AtanRatio) = q11EdgeS004G015082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G015082E2AtanH0 : Rat := ((1703099068624969530492462519768904549050167506070390093245180819693749559264901176633386175162047994595343161487830993 : Rat) / (693 * 2 ^ 380))
def q11EdgeS004G015082E2AtanH1 : Rat := ((7501108678329879594602668763440435104215827025329218901808949880579813826303956589220862598911 : Rat) / (693 * 2 ^ 304))
def q11EdgeS004G015082E2AtanH2 : Rat := ((297619486748964066067536822042871271064362977964315990969642251057158133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G015082E2AtanH3 : Rat := ((562488908302256037865628472665343841659145765279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G015082E2AtanH4 : Rat := ((826936732103117925026471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G015082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082E2AtanP1 : Rat := ((466640986882181398225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G015082E2AtanP2 : Rat := ((217753810638376191775389319074216033150625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G015082E2AtanP3 : Rat := ((101612853093647516706777351090624471531038899186781314532640625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G015082E2AtanP4 : Rat := ((47416722047533796352287539149081069669861746504527833351347105925364668963937890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G015082E2AtanP5 : Rat := ((22126585970979259753294210003044217308459744637792196293321168256579789127440961883631146703619619140625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G015082E2AtanP6 : Rat := ((10325171913831191706651479545548171296700250510765326987114901072958024227681174038887576028728363583884977938268535400390625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G015082E2AtanH6_exact : hsum (-q11EdgeS004G015082E2AtanDown ^ 2) 6 0 = q11EdgeS004G015082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G015082E2AtanDown = N3.frac (-21601874615) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21601874615 : Int) * (-21601874615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466640986882181398225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E2AtanDown ^ 2) = (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) := pow_two q11EdgeS004G015082E2AtanDown
  have hBridge8 : (q11EdgeS004G015082E2AtanDown ^ 2) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082E2AtanDown ^ 2)) = N3.frac (-466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G015082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G015082E2AtanH5_exact : hsum (-q11EdgeS004G015082E2AtanDown ^ 2) 5 1 = q11EdgeS004G015082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G015082E2AtanDown = N3.frac (-21601874615) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21601874615 : Int) * (-21601874615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466640986882181398225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E2AtanDown ^ 2) = (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) := pow_two q11EdgeS004G015082E2AtanDown
  have hBridge8 : (q11EdgeS004G015082E2AtanDown ^ 2) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082E2AtanDown ^ 2)) = N3.frac (-466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-466640986882181398225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082E2AtanDown ^ 2)) * q11EdgeS004G015082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082E2AtanDown ^ 2)) * q11EdgeS004G015082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082E2AtanDown ^ 2)) * q11EdgeS004G015082E2AtanH6)) = q11EdgeS004G015082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082E2AtanDown ^ 2) 5 0 q11EdgeS004G015082E2AtanH6 q11EdgeS004G015082E2AtanH5 q11EdgeS004G015082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5a313924b31a3a99 : q11EdgeS004G015082E2AtanH4 = N3.frac (826936732103117925026471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G015082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E2AtanH4_exact : hsum (-q11EdgeS004G015082E2AtanDown ^ 2) 4 2 = q11EdgeS004G015082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G015082E2AtanDown = N3.frac (-21601874615) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21601874615 : Int) * (-21601874615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466640986882181398225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E2AtanDown ^ 2) = (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) := pow_two q11EdgeS004G015082E2AtanDown
  have hBridge8 : (q11EdgeS004G015082E2AtanDown ^ 2) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082E2AtanDown ^ 2)) = N3.frac (-466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082E2AtanH4 = N3.frac (826936732103117925026471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5a313924b31a3a99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-466640986882181398225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-466640986882181398225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082E2AtanDown ^ 2)) * q11EdgeS004G015082E2AtanH5) = N3.frac (-466640986882181398225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-466640986882181398225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826936732103117925026471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082E2AtanDown ^ 2)) * q11EdgeS004G015082E2AtanH5)) = N3.frac (826936732103117925026471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826936732103117925026471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826936732103117925026471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082E2AtanDown ^ 2)) * q11EdgeS004G015082E2AtanH5)) = q11EdgeS004G015082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082E2AtanDown ^ 2) 4 1 q11EdgeS004G015082E2AtanH5 q11EdgeS004G015082E2AtanH4 q11EdgeS004G015082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_12eea4a199c7bc9f : q11EdgeS004G015082E2AtanH3 = N3.frac (562488908302256037865628472665343841659145765279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G015082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E2AtanH3_exact : hsum (-q11EdgeS004G015082E2AtanDown ^ 2) 3 3 = q11EdgeS004G015082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G015082E2AtanDown = N3.frac (-21601874615) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21601874615 : Int) * (-21601874615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466640986882181398225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E2AtanDown ^ 2) = (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) := pow_two q11EdgeS004G015082E2AtanDown
  have hBridge8 : (q11EdgeS004G015082E2AtanDown ^ 2) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082E2AtanDown ^ 2)) = N3.frac (-466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082E2AtanH3 = N3.frac (562488908302256037865628472665343841659145765279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_12eea4a199c7bc9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082E2AtanH4 = N3.frac (826936732103117925026471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5a313924b31a3a99
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-466640986882181398225 : Int) * (826936732103117925026471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-385882572757725004778967319522318906917413975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082E2AtanDown ^ 2)) * q11EdgeS004G015082E2AtanH4) = N3.frac (-385882572757725004778967319522318906917413975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-385882572757725004778967319522318906917413975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562488908302256037865628472665343841659145765279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082E2AtanDown ^ 2)) * q11EdgeS004G015082E2AtanH4)) = N3.frac (562488908302256037865628472665343841659145765279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562488908302256037865628472665343841659145765279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562488908302256037865628472665343841659145765279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082E2AtanDown ^ 2)) * q11EdgeS004G015082E2AtanH4)) = q11EdgeS004G015082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082E2AtanDown ^ 2) 3 2 q11EdgeS004G015082E2AtanH4 q11EdgeS004G015082E2AtanH3 q11EdgeS004G015082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b95927870c4aee5a : q11EdgeS004G015082E2AtanH2 = N3.frac (297619486748964066067536822042871271064362977964315990969642251057158133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G015082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E2AtanH2_exact : hsum (-q11EdgeS004G015082E2AtanDown ^ 2) 2 4 = q11EdgeS004G015082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G015082E2AtanDown = N3.frac (-21601874615) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21601874615 : Int) * (-21601874615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466640986882181398225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E2AtanDown ^ 2) = (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) := pow_two q11EdgeS004G015082E2AtanDown
  have hBridge8 : (q11EdgeS004G015082E2AtanDown ^ 2) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082E2AtanDown ^ 2)) = N3.frac (-466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082E2AtanH2 = N3.frac (297619486748964066067536822042871271064362977964315990969642251057158133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b95927870c4aee5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082E2AtanH3 = N3.frac (562488908302256037865628472665343841659145765279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_12eea4a199c7bc9f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-466640986882181398225 : Int) * (562488908302256037865628472665343841659145765279 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-262480379280445595146208248400478768985135878562775340166915877229775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082E2AtanDown ^ 2)) * q11EdgeS004G015082E2AtanH3) = N3.frac (-262480379280445595146208248400478768985135878562775340166915877229775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-262480379280445595146208248400478768985135878562775340166915877229775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297619486748964066067536822042871271064362977964315990969642251057158133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082E2AtanDown ^ 2)) * q11EdgeS004G015082E2AtanH3)) = N3.frac (297619486748964066067536822042871271064362977964315990969642251057158133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297619486748964066067536822042871271064362977964315990969642251057158133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297619486748964066067536822042871271064362977964315990969642251057158133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082E2AtanDown ^ 2)) * q11EdgeS004G015082E2AtanH3)) = q11EdgeS004G015082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082E2AtanDown ^ 2) 2 3 q11EdgeS004G015082E2AtanH3 q11EdgeS004G015082E2AtanH2 q11EdgeS004G015082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5a075dc8e8770db9 : q11EdgeS004G015082E2AtanH1 = N3.frac (7501108678329879594602668763440435104215827025329218901808949880579813826303956589220862598911) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G015082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E2AtanH1_exact : hsum (-q11EdgeS004G015082E2AtanDown ^ 2) 1 5 = q11EdgeS004G015082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G015082E2AtanDown = N3.frac (-21601874615) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21601874615 : Int) * (-21601874615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466640986882181398225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E2AtanDown ^ 2) = (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) := pow_two q11EdgeS004G015082E2AtanDown
  have hBridge8 : (q11EdgeS004G015082E2AtanDown ^ 2) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082E2AtanDown ^ 2)) = N3.frac (-466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082E2AtanH1 = N3.frac (7501108678329879594602668763440435104215827025329218901808949880579813826303956589220862598911) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5a075dc8e8770db9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082E2AtanH2 = N3.frac (297619486748964066067536822042871271064362977964315990969642251057158133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b95927870c4aee5a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-466640986882181398225 : Int) * (297619486748964066067536822042871271064362977964315990969642251057158133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-27776290202380980245506500920626579030400157660081480542225220233979457621335876832974102785 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082E2AtanDown ^ 2)) * q11EdgeS004G015082E2AtanH2) = N3.frac (-27776290202380980245506500920626579030400157660081480542225220233979457621335876832974102785) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-27776290202380980245506500920626579030400157660081480542225220233979457621335876832974102785 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7501108678329879594602668763440435104215827025329218901808949880579813826303956589220862598911 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082E2AtanDown ^ 2)) * q11EdgeS004G015082E2AtanH2)) = N3.frac (7501108678329879594602668763440435104215827025329218901808949880579813826303956589220862598911) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7501108678329879594602668763440435104215827025329218901808949880579813826303956589220862598911 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7501108678329879594602668763440435104215827025329218901808949880579813826303956589220862598911 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082E2AtanDown ^ 2)) * q11EdgeS004G015082E2AtanH2)) = q11EdgeS004G015082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082E2AtanDown ^ 2) 1 4 q11EdgeS004G015082E2AtanH2 q11EdgeS004G015082E2AtanH1 q11EdgeS004G015082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c91ba7003bd3d8bf : q11EdgeS004G015082E2AtanH0 = N3.frac (1703099068624969530492462519768904549050167506070390093245180819693749559264901176633386175162047994595343161487830993) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G015082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E2AtanH0_exact : hsum (-q11EdgeS004G015082E2AtanDown ^ 2) 0 6 = q11EdgeS004G015082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G015082E2AtanDown = N3.frac (-21601874615) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21601874615 : Int) * (-21601874615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466640986882181398225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082E2AtanDown ^ 2) = (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) := pow_two q11EdgeS004G015082E2AtanDown
  have hBridge8 : (q11EdgeS004G015082E2AtanDown ^ 2) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082E2AtanDown ^ 2)) = N3.frac (-466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082E2AtanH0 = N3.frac (1703099068624969530492462519768904549050167506070390093245180819693749559264901176633386175162047994595343161487830993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c91ba7003bd3d8bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082E2AtanH1 = N3.frac (7501108678329879594602668763440435104215827025329218901808949880579813826303956589220862598911) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5a075dc8e8770db9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-466640986882181398225 : Int) * (7501108678329879594602668763440435104215827025329218901808949880579813826303956589220862598911 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-3500324756366350389373404568565723882348701081644565560329638377643264963071757973494232002654914097093913342332975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082E2AtanDown ^ 2)) * q11EdgeS004G015082E2AtanH1) = N3.frac (-3500324756366350389373404568565723882348701081644565560329638377643264963071757973494232002654914097093913342332975) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-3500324756366350389373404568565723882348701081644565560329638377643264963071757973494232002654914097093913342332975 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1703099068624969530492462519768904549050167506070390093245180819693749559264901176633386175162047994595343161487830993 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082E2AtanDown ^ 2)) * q11EdgeS004G015082E2AtanH1)) = N3.frac (1703099068624969530492462519768904549050167506070390093245180819693749559264901176633386175162047994595343161487830993) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1703099068624969530492462519768904549050167506070390093245180819693749559264901176633386175162047994595343161487830993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1703099068624969530492462519768904549050167506070390093245180819693749559264901176633386175162047994595343161487830993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082E2AtanDown ^ 2)) * q11EdgeS004G015082E2AtanH1)) = q11EdgeS004G015082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082E2AtanDown ^ 2) 0 5 q11EdgeS004G015082E2AtanH1 q11EdgeS004G015082E2AtanH0 q11EdgeS004G015082E2AtanH1_exact hBridge33
theorem q11EdgeS004G015082E2AtanP0_exact : (q11EdgeS004G015082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G015082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G015082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5de9fc2f1644546d : q11EdgeS004G015082E2AtanP1 = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G015082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E2AtanP1_exact : (q11EdgeS004G015082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G015082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G015082E2AtanP1 = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5de9fc2f1644546d
  have hBridge2 : q11EdgeS004G015082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082E2AtanDown = N3.frac (-21601874615) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21601874615 : Int) * (-21601874615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466640986882181398225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E2AtanDown ^ 2) = (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) := pow_two q11EdgeS004G015082E2AtanDown
  have hBridge10 : (q11EdgeS004G015082E2AtanDown ^ 2) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (466640986882181398225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466640986882181398225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082E2AtanP0 * (q11EdgeS004G015082E2AtanDown ^ 2)) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (466640986882181398225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (466640986882181398225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082E2AtanP0 * (q11EdgeS004G015082E2AtanDown ^ 2)) = q11EdgeS004G015082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E2AtanDown ^ 2) 0 q11EdgeS004G015082E2AtanP0 q11EdgeS004G015082E2AtanP1 q11EdgeS004G015082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_01f1de123d4afaf5 : q11EdgeS004G015082E2AtanP2 = N3.frac (217753810638376191775389319074216033150625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G015082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E2AtanP2_exact : (q11EdgeS004G015082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G015082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G015082E2AtanP2 = N3.frac (217753810638376191775389319074216033150625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_01f1de123d4afaf5
  have hBridge2 : q11EdgeS004G015082E2AtanP1 = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5de9fc2f1644546d
  have hBridge3 : q11EdgeS004G015082E2AtanDown = N3.frac (-21601874615) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21601874615 : Int) * (-21601874615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466640986882181398225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E2AtanDown ^ 2) = (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) := pow_two q11EdgeS004G015082E2AtanDown
  have hBridge10 : (q11EdgeS004G015082E2AtanDown ^ 2) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (466640986882181398225 : Int) * (466640986882181398225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (217753810638376191775389319074216033150625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082E2AtanP1 * (q11EdgeS004G015082E2AtanDown ^ 2)) = N3.frac (217753810638376191775389319074216033150625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217753810638376191775389319074216033150625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (217753810638376191775389319074216033150625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082E2AtanP1 * (q11EdgeS004G015082E2AtanDown ^ 2)) = q11EdgeS004G015082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E2AtanDown ^ 2) 1 q11EdgeS004G015082E2AtanP1 q11EdgeS004G015082E2AtanP2 q11EdgeS004G015082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2b3cf78fcf063136 : q11EdgeS004G015082E2AtanP3 = N3.frac (101612853093647516706777351090624471531038899186781314532640625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G015082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E2AtanP3_exact : (q11EdgeS004G015082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G015082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G015082E2AtanP3 = N3.frac (101612853093647516706777351090624471531038899186781314532640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2b3cf78fcf063136
  have hBridge2 : q11EdgeS004G015082E2AtanP2 = N3.frac (217753810638376191775389319074216033150625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_01f1de123d4afaf5
  have hBridge3 : q11EdgeS004G015082E2AtanDown = N3.frac (-21601874615) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21601874615 : Int) * (-21601874615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466640986882181398225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E2AtanDown ^ 2) = (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) := pow_two q11EdgeS004G015082E2AtanDown
  have hBridge10 : (q11EdgeS004G015082E2AtanDown ^ 2) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217753810638376191775389319074216033150625 : Int) * (466640986882181398225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (101612853093647516706777351090624471531038899186781314532640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082E2AtanP2 * (q11EdgeS004G015082E2AtanDown ^ 2)) = N3.frac (101612853093647516706777351090624471531038899186781314532640625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101612853093647516706777351090624471531038899186781314532640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (101612853093647516706777351090624471531038899186781314532640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082E2AtanP2 * (q11EdgeS004G015082E2AtanDown ^ 2)) = q11EdgeS004G015082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E2AtanDown ^ 2) 2 q11EdgeS004G015082E2AtanP2 q11EdgeS004G015082E2AtanP3 q11EdgeS004G015082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7dd595159d103acc : q11EdgeS004G015082E2AtanP4 = N3.frac (47416722047533796352287539149081069669861746504527833351347105925364668963937890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G015082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E2AtanP4_exact : (q11EdgeS004G015082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G015082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G015082E2AtanP4 = N3.frac (47416722047533796352287539149081069669861746504527833351347105925364668963937890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7dd595159d103acc
  have hBridge2 : q11EdgeS004G015082E2AtanP3 = N3.frac (101612853093647516706777351090624471531038899186781314532640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2b3cf78fcf063136
  have hBridge3 : q11EdgeS004G015082E2AtanDown = N3.frac (-21601874615) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21601874615 : Int) * (-21601874615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466640986882181398225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E2AtanDown ^ 2) = (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) := pow_two q11EdgeS004G015082E2AtanDown
  have hBridge10 : (q11EdgeS004G015082E2AtanDown ^ 2) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101612853093647516706777351090624471531038899186781314532640625 : Int) * (466640986882181398225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (47416722047533796352287539149081069669861746504527833351347105925364668963937890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082E2AtanP3 * (q11EdgeS004G015082E2AtanDown ^ 2)) = N3.frac (47416722047533796352287539149081069669861746504527833351347105925364668963937890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47416722047533796352287539149081069669861746504527833351347105925364668963937890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (47416722047533796352287539149081069669861746504527833351347105925364668963937890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082E2AtanP3 * (q11EdgeS004G015082E2AtanDown ^ 2)) = q11EdgeS004G015082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E2AtanDown ^ 2) 3 q11EdgeS004G015082E2AtanP3 q11EdgeS004G015082E2AtanP4 q11EdgeS004G015082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c18bac83a6602734 : q11EdgeS004G015082E2AtanP5 = N3.frac (22126585970979259753294210003044217308459744637792196293321168256579789127440961883631146703619619140625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G015082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E2AtanP5_exact : (q11EdgeS004G015082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G015082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G015082E2AtanP5 = N3.frac (22126585970979259753294210003044217308459744637792196293321168256579789127440961883631146703619619140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c18bac83a6602734
  have hBridge2 : q11EdgeS004G015082E2AtanP4 = N3.frac (47416722047533796352287539149081069669861746504527833351347105925364668963937890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7dd595159d103acc
  have hBridge3 : q11EdgeS004G015082E2AtanDown = N3.frac (-21601874615) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21601874615 : Int) * (-21601874615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466640986882181398225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E2AtanDown ^ 2) = (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) := pow_two q11EdgeS004G015082E2AtanDown
  have hBridge10 : (q11EdgeS004G015082E2AtanDown ^ 2) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47416722047533796352287539149081069669861746504527833351347105925364668963937890625 : Int) * (466640986882181398225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (22126585970979259753294210003044217308459744637792196293321168256579789127440961883631146703619619140625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082E2AtanP4 * (q11EdgeS004G015082E2AtanDown ^ 2)) = N3.frac (22126585970979259753294210003044217308459744637792196293321168256579789127440961883631146703619619140625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22126585970979259753294210003044217308459744637792196293321168256579789127440961883631146703619619140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (22126585970979259753294210003044217308459744637792196293321168256579789127440961883631146703619619140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082E2AtanP4 * (q11EdgeS004G015082E2AtanDown ^ 2)) = q11EdgeS004G015082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E2AtanDown ^ 2) 4 q11EdgeS004G015082E2AtanP4 q11EdgeS004G015082E2AtanP5 q11EdgeS004G015082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_30d4a01926610d9f : q11EdgeS004G015082E2AtanP6 = N3.frac (10325171913831191706651479545548171296700250510765326987114901072958024227681174038887576028728363583884977938268535400390625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G015082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E2AtanP6_exact : (q11EdgeS004G015082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G015082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G015082E2AtanP6 = N3.frac (10325171913831191706651479545548171296700250510765326987114901072958024227681174038887576028728363583884977938268535400390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_30d4a01926610d9f
  have hBridge2 : q11EdgeS004G015082E2AtanP5 = N3.frac (22126585970979259753294210003044217308459744637792196293321168256579789127440961883631146703619619140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c18bac83a6602734
  have hBridge3 : q11EdgeS004G015082E2AtanDown = N3.frac (-21601874615) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21601874615 : Int) * (-21601874615 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (466640986882181398225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082E2AtanDown ^ 2) = (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanDown) := pow_two q11EdgeS004G015082E2AtanDown
  have hBridge10 : (q11EdgeS004G015082E2AtanDown ^ 2) = N3.frac (466640986882181398225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22126585970979259753294210003044217308459744637792196293321168256579789127440961883631146703619619140625 : Int) * (466640986882181398225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (10325171913831191706651479545548171296700250510765326987114901072958024227681174038887576028728363583884977938268535400390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082E2AtanP5 * (q11EdgeS004G015082E2AtanDown ^ 2)) = N3.frac (10325171913831191706651479545548171296700250510765326987114901072958024227681174038887576028728363583884977938268535400390625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10325171913831191706651479545548171296700250510765326987114901072958024227681174038887576028728363583884977938268535400390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (10325171913831191706651479545548171296700250510765326987114901072958024227681174038887576028728363583884977938268535400390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082E2AtanP5 * (q11EdgeS004G015082E2AtanDown ^ 2)) = q11EdgeS004G015082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082E2AtanDown ^ 2) 5 q11EdgeS004G015082E2AtanP5 q11EdgeS004G015082E2AtanP6 q11EdgeS004G015082E2AtanP5_exact hBridge19
def q11EdgeS004G015082E2AtanSeries : QI := ⟨((-36137189669310283695408005556931272075223598217882174988328680532026604383729950098547904273126234805453681787641334386944223167047135883446663698021635 : Rat) / (9009 * 2 ^ 494)), ((-36137189668890896793414823309637198116578775139556667576115194551872190417953557251230390793792288191221027782593798138841954377135810604012909296780029 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS004G015082E2AtanShifted : QI := ⟨((36594530597248239769409137542394867540824340096993698251088091406362652489042582912854658236097787615962943479584315108154793263917463739263412870562523161903072465441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((36594530597448219028382613950816066695433530985475077967978415753944265815015431194854164302993749447776819935953554654379937820297789259623915159857023416087339937247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G015082E2AtanPositive : QI := ⟨((36594530597248239769409137542394867540824340096993698251088091406362652489042582912854658236097787615962943479584315108154793263917463739263412870562523161903072465441 : Rat) / (4295825958251953125 * 2 ^ 494)), ((36594530597448219028382613950816066695433530985475077967978415753944265815015431194854164302993749447776819935953554654379937820297789259623915159857023416087339937247 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G015082E2AtanValue : QI := ⟨((91563308255 : Rat) / 549755813888), ((2861353383 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_39fef91f2ca895fc : q11EdgeS004G015082E2AtanSeries.lo = N3.frac (-36137189669310283695408005556931272075223598217882174988328680532026604383729950098547904273126234805453681787641334386944223167047135883446663698021635) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba873fd89f6b4587 : q11EdgeS004G015082E2AtanSeries.hi = N3.frac (-36137189668890896793414823309637198116578775139556667576115194551872190417953557251230390793792288191221027782593798138841954377135810604012909296780029) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E2AtanSeries_exact : atser q11EdgeS004G015082E2AtanRatio = q11EdgeS004G015082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G015082E2AtanRatio q11EdgeS004G015082E2AtanDown q11EdgeS004G015082E2AtanUp q11EdgeS004G015082E2AtanH0 q11EdgeS004G015082E2AtanP6 q11EdgeS004G015082E2AtanSeries
    q11EdgeS004G015082E2AtanDown_exact q11EdgeS004G015082E2AtanUp_exact q11EdgeS004G015082E2AtanH0_exact q11EdgeS004G015082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082E2AtanDown = N3.frac (-21601874615) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G015082E2AtanUp = N3.frac (-86407498459) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G015082E2AtanH0 = N3.frac (1703099068624969530492462519768904549050167506070390093245180819693749559264901176633386175162047994595343161487830993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c91ba7003bd3d8bf
  have hBridge7 : q11EdgeS004G015082E2AtanP6 = N3.frac (10325171913831191706651479545548171296700250510765326987114901072958024227681174038887576028728363583884977938268535400390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_30d4a01926610d9f
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-21601874615 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21601874614 rfl
  have hBridge11 : q11EdgeS004G015082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-21601874615 : Int) * (1703099068624969530492462519768904549050167506070390093245180819693749559264901176633386175162047994595343161487830993 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (-36790132537359872255893594554634834844484835810879818158420554520027300678451906788000375978724988085860800637357821959096942695 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanH0) = N3.frac (-36790132537359872255893594554634834844484835810879818158420554520027300678451906788000375978724988085860800637357821959096942695) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G015082E2AtanDown) = N3.frac (21601874615) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-21601874615) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (21601874615 : Int) * (10325171913831191706651479545548171296700250510765326987114901072958024227681174038887576028728363583884977938268535400390625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (223043069060900987523113122647168777793860774772642301265131813576168206524500933784042551453869748033215328004518111918927103271484375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G015082E2AtanDown) * q11EdgeS004G015082E2AtanP6) = N3.frac (223043069060900987523113122647168777793860774772642301265131813576168206524500933784042551453869748033215328004518111918927103271484375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (223043069060900987523113122647168777793860774772642301265131813576168206524500933784042551453869748033215328004518111918927103271484375 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (223043069060900987523113122647168777793860774772642301265131813576168206524500933784042551453869748033215328004518111918927103271484375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G015082E2AtanDown) * q11EdgeS004G015082E2AtanP6) / (13 : Rat)) = N3.frac (223043069060900987523113122647168777793860774772642301265131813576168206524500933784042551453869748033215328004518111918927103271484375) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-36790132537359872255893594554634834844484835810879818158420554520027300678451906788000375978724988085860800637357821959096942695 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (223043069060900987523113122647168777793860774772642301265131813576168206524500933784042551453869748033215328004518111918927103271484375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-36137189669310283695408005556931272075223598217882174988328680532026604383729950098547904273126234805453681787641334386944223167047135883446663698021635 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanH0) - (((-q11EdgeS004G015082E2AtanDown) * q11EdgeS004G015082E2AtanP6) / (13 : Rat))) = N3.frac (-36137189669310283695408005556931272075223598217882174988328680532026604383729950098547904273126234805453681787641334386944223167047135883446663698021635) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-36790132537359872255893594554634834844484835810879818158420554520027300678451906788000375978724988085860800637357821959096942695 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (223043069060900987523113122647168777793860774772642301265131813576168206524500933784042551453869748033215328004518111918927103271484375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-36137189669309974557714287148162565040435609241956152697294845649797050911036333529413661314832010122477366724170560350499608904944016250481529420677885 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanH0) + (((-q11EdgeS004G015082E2AtanDown) * q11EdgeS004G015082E2AtanP6) / (13 : Rat))) = N3.frac (-36137189669309974557714287148162565040435609241956152697294845649797050911036333529413661314832010122477366724170560350499608904944016250481529420677885) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-86407498459 : Int) * 274877906944 - (-21601874615 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G015082E2AtanUp - q11EdgeS004G015082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-36137189669309974557714287148162565040435609241956152697294845649797050911036333529413661314832010122477366724170560350499608904944016250481529420677885 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (-36137189668890896793414823309637198116578775139556667576115194551872190417953557251230390793792288191221027782593798138841954377135810604012909296780029 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanH0) + (((-q11EdgeS004G015082E2AtanDown) * q11EdgeS004G015082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G015082E2AtanUp - q11EdgeS004G015082E2AtanDown)) = N3.frac (-36137189668890896793414823309637198116578775139556667576115194551872190417953557251230390793792288191221027782593798138841954377135810604012909296780029) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G015082E2AtanSeries.lo = N3.frac (-36137189669310283695408005556931272075223598217882174988328680532026604383729950098547904273126234805453681787641334386944223167047135883446663698021635) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39fef91f2ca895fc
  have hBridge53 : q11EdgeS004G015082E2AtanSeries.hi = N3.frac (-36137189668890896793414823309637198116578775139556667576115194551872190417953557251230390793792288191221027782593798138841954377135810604012909296780029) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ba873fd89f6b4587
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-36137189669310283695408005556931272075223598217882174988328680532026604383729950098547904273126234805453681787641334386944223167047135883446663698021635 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (-36137189669310283695408005556931272075223598217882174988328680532026604383729950098547904273126234805453681787641334386944223167047135883446663698021635 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanH0) - (((-q11EdgeS004G015082E2AtanDown) * q11EdgeS004G015082E2AtanP6) / (13 : Rat))) = q11EdgeS004G015082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-36137189668890896793414823309637198116578775139556667576115194551872190417953557251230390793792288191221027782593798138841954377135810604012909296780029 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (-36137189668890896793414823309637198116578775139556667576115194551872190417953557251230390793792288191221027782593798138841954377135810604012909296780029 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G015082E2AtanDown * q11EdgeS004G015082E2AtanH0) + (((-q11EdgeS004G015082E2AtanDown) * q11EdgeS004G015082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G015082E2AtanUp - q11EdgeS004G015082E2AtanDown)) = q11EdgeS004G015082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_661456bb6b399e29 : q11EdgeS004G015082E2AtanShifted.lo = N3.frac (36594530597248239769409137542394867540824340096993698251088091406362652489042582912854658236097787615962943479584315108154793263917463739263412870562523161903072465441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ea53516ec64025e : q11EdgeS004G015082E2AtanShifted.hi = N3.frac (36594530597448219028382613950816066695433530985475077967978415753944265815015431194854164302993749447776819935953554654379937820297789259623915159857023416087339937247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E2AtanShifted_exact : atanS q11EdgeS004G015082E2AtanReduced = q11EdgeS004G015082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G015082E2AtanReduced q11EdgeS004G015082E2AtanRatio q11EdgeS004G015082E2AtanIndex q11EdgeS004G015082E2AtanSeries q11EdgeS004G015082E2AtanShifted
    q11EdgeS004G015082E2AtanIndex_exact q11EdgeS004G015082E2AtanRatio_exact q11EdgeS004G015082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G015082E2AtanSeries.lo = N3.frac (-36137189669310283695408005556931272075223598217882174988328680532026604383729950098547904273126234805453681787641334386944223167047135883446663698021635) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39fef91f2ca895fc
  have hBridge9 : q11EdgeS004G015082E2AtanSeries.hi = N3.frac (-36137189668890896793414823309637198116578775139556667576115194551872190417953557251230390793792288191221027782593798138841954377135810604012909296780029) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ba873fd89f6b4587
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (-36137189669310283695408005556931272075223598217882174988328680532026604383729950098547904273126234805453681787641334386944223167047135883446663698021635 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (36594530597248239769409137542394867540824340096993698251088091406362652489042582912854658236097787615962943479584315108154793263917463739263412870562523161903072465441 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G015082E2AtanSeries.lo) = N3.frac (36594530597248239769409137542394867540824340096993698251088091406362652489042582912854658236097787615962943479584315108154793263917463739263412870562523161903072465441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (-36137189668890896793414823309637198116578775139556667576115194551872190417953557251230390793792288191221027782593798138841954377135810604012909296780029 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (36594530597448219028382613950816066695433530985475077967978415753944265815015431194854164302993749447776819935953554654379937820297789259623915159857023416087339937247 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G015082E2AtanSeries.hi) = N3.frac (36594530597448219028382613950816066695433530985475077967978415753944265815015431194854164302993749447776819935953554654379937820297789259623915159857023416087339937247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G015082E2AtanShifted.lo = N3.frac (36594530597248239769409137542394867540824340096993698251088091406362652489042582912854658236097787615962943479584315108154793263917463739263412870562523161903072465441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_661456bb6b399e29
  have hBridge21 : q11EdgeS004G015082E2AtanShifted.hi = N3.frac (36594530597448219028382613950816066695433530985475077967978415753944265815015431194854164302993749447776819935953554654379937820297789259623915159857023416087339937247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9ea53516ec64025e
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (36594530597248239769409137542394867540824340096993698251088091406362652489042582912854658236097787615962943479584315108154793263917463739263412870562523161903072465441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (36594530597248239769409137542394867540824340096993698251088091406362652489042582912854658236097787615962943479584315108154793263917463739263412870562523161903072465441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G015082E2AtanSeries.lo) = q11EdgeS004G015082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (36594530597448219028382613950816066695433530985475077967978415753944265815015431194854164302993749447776819935953554654379937820297789259623915159857023416087339937247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (36594530597448219028382613950816066695433530985475077967978415753944265815015431194854164302993749447776819935953554654379937820297789259623915159857023416087339937247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G015082E2AtanSeries.hi) = q11EdgeS004G015082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G015082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6095035246e30f05 : q11EdgeS004G015082E2AtanPositive.lo = N3.frac (36594530597248239769409137542394867540824340096993698251088091406362652489042582912854658236097787615962943479584315108154793263917463739263412870562523161903072465441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a767da1ccd3a119 : q11EdgeS004G015082E2AtanPositive.hi = N3.frac (36594530597448219028382613950816066695433530985475077967978415753944265815015431194854164302993749447776819935953554654379937820297789259623915159857023416087339937247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G015082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082E2AtanPositive_exact : atanP q11EdgeS004G015082E2AtanMagnitude = q11EdgeS004G015082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G015082E2AtanMagnitude q11EdgeS004G015082E2AtanReduced q11EdgeS004G015082E2AtanShifted q11EdgeS004G015082E2AtanPositive
    q11EdgeS004G015082E2AtanReduced_exact q11EdgeS004G015082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082E2AtanMagnitude = N3.frac (666085601642676049) (3962200579687500000) := rfl
  have hInt5 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (666085601642676049 : Int) * 1 ≤ (1 : Int) * 3962200579687500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3296114978044823951 rfl
  have hBridge8 : q11EdgeS004G015082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082E2AtanShifted.lo = N3.frac (36594530597248239769409137542394867540824340096993698251088091406362652489042582912854658236097787615962943479584315108154793263917463739263412870562523161903072465441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_661456bb6b399e29
  have hBridge10 : q11EdgeS004G015082E2AtanShifted.hi = N3.frac (36594530597448219028382613950816066695433530985475077967978415753944265815015431194854164302993749447776819935953554654379937820297789259623915159857023416087339937247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9ea53516ec64025e
  have hBridge11 : q11EdgeS004G015082E2AtanPositive.lo = N3.frac (36594530597248239769409137542394867540824340096993698251088091406362652489042582912854658236097787615962943479584315108154793263917463739263412870562523161903072465441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6095035246e30f05
  have hBridge12 : q11EdgeS004G015082E2AtanPositive.hi = N3.frac (36594530597448219028382613950816066695433530985475077967978415753944265815015431194854164302993749447776819935953554654379937820297789259623915159857023416087339937247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a767da1ccd3a119
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (36594530597248239769409137542394867540824340096993698251088091406362652489042582912854658236097787615962943479584315108154793263917463739263412870562523161903072465441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (36594530597248239769409137542394867540824340096993698251088091406362652489042582912854658236097787615962943479584315108154793263917463739263412870562523161903072465441 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G015082E2AtanShifted.lo = q11EdgeS004G015082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (36594530597448219028382613950816066695433530985475077967978415753944265815015431194854164302993749447776819935953554654379937820297789259623915159857023416087339937247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (36594530597448219028382613950816066695433530985475077967978415753944265815015431194854164302993749447776819935953554654379937820297789259623915159857023416087339937247 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G015082E2AtanShifted.hi = q11EdgeS004G015082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G015082E2AtanValue_exact : atanI q11EdgeS004G015082E2AtanArgument = q11EdgeS004G015082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G015082E2AtanArgument q11EdgeS004G015082E2AtanMagnitude q11EdgeS004G015082E2AtanPositive q11EdgeS004G015082E2AtanValue
    q11EdgeS004G015082E2AtanMagnitude_exact q11EdgeS004G015082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082E2AtanArgument = N3.frac (666085601642676049) (3962200579687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3962200579687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3962200579687499999 rfl
  have hInt7 : (0 : Int) * 3962200579687500000 ≤ (666085601642676049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 666085601642676049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G015082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082E2AtanPositive.lo = N3.frac (36594530597248239769409137542394867540824340096993698251088091406362652489042582912854658236097787615962943479584315108154793263917463739263412870562523161903072465441) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6095035246e30f05
  have hBridge10 : q11EdgeS004G015082E2AtanPositive.hi = N3.frac (36594530597448219028382613950816066695433530985475077967978415753944265815015431194854164302993749447776819935953554654379937820297789259623915159857023416087339937247) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a767da1ccd3a119
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (183126616510 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (36594530597248239769409137542394867540824340096993698251088091406362652489042582912854658236097787615962943479584315108154793263917463739263412870562523161903072465441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 180490009391125780569602098554084458691917433735483887199018135955843651642289106155095265737383913668714680915661816298420954890178503703724857245749596412719415689216 rfl
  have hInt13 : (36594530597248239769409137542394867540824340096993698251088091406362652489042582912854658236097787615962943479584315108154793263917463739263412870562523161903072465441 : Int) * 1099511627776 < ((183126616510 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39227433497911516403185475220967379186903821477553027629811122241538957693861428779778466157139517332682825509906560777087567085561403814434269282250403587280584310783 rfl
  have hBridge14 : (rdn q11EdgeS004G015082E2AtanPositive.lo) = N3.frac (183126616510) 1099511627776 := root129_rdn_cert (183126616510 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((183126616512 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (36594530597448219028382613950816066695433530985475077967978415753944265815015431194854164302993749447776819935953554654379937820297789259623915159857023416087339937247 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 180652087057453784229541401489259187737565679706877536644253754807080755626500566860988075181702527874422390855373726589549552346768698624736163840339279388302662172671 rfl
  have hInt17 : (36594530597448219028382613950816066695433530985475077967978415753944265815015431194854164302993749447776819935953554654379937820297789259623915159857023416087339937247 : Int) * 1099511627776 ≤ (183126616512 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39065355831583512743246172285792650141255575506159378184575503390301853709649968073885656712820903126975115570194650485958969628971208893422962687660720611697337827328 rfl
  have hBridge18 : (rup q11EdgeS004G015082E2AtanPositive.hi) = N3.frac (183126616512) 1099511627776 := root129_rup_cert (183126616512 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G015082E2AtanValue.lo = N3.frac (91563308255) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G015082E2AtanValue.hi = N3.frac (2861353383) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (183126616510 : Int) * 549755813888 = (91563308255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G015082E2AtanPositive.lo) = q11EdgeS004G015082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (183126616512 : Int) * 17179869184 = (2861353383 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G015082E2AtanPositive.hi) = q11EdgeS004G015082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G015082E2 : EV := ⟨⟨((-10744992591 : Rat) / 274877906944), ((-42979970361 : Rat) / 1099511627776)⟩, ⟨((-344444788089 : Rat) / 1099511627776), ((-43055598511 : Rat) / 137438953472)⟩, ⟨((91563308255 : Rat) / 549755813888), ((2861353383 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS004G015082E2AtU_exact : edge q11EdgeS004G015082E2U q11EdgeS004G015082Y = q11EdgeS004G015082E2 := by
  refine q11Edge082_exact q11EdgeS004G015082E2U q11EdgeS004G015082Y q11EdgeS004G015082E2LogArgument q11EdgeS004G015082E2AtanArgument q11EdgeS004G015082E2LogValue q11EdgeS004G015082E2AtanValue q11EdgeS004G015082E2
    q11EdgeS004G015082E2LogArgument_exact q11EdgeS004G015082E2AtanArgument_exact q11EdgeS004G015082E2LogValue_exact q11EdgeS004G015082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082E2U = N3.frac (666085601642676049) (5495913327066005000) := rfl
  have hBridge5 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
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
  have hInt17 : 0 < (5495913327066005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5495913327066004999 rfl
  have hInt18 : (0 : Int) * 5495913327066005000 ≤ (666085601642676049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 666085601642676049 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G015082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1099182665413201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099182665413200 rfl
  have hInt22 : (0 : Int) * 1099182665413201 ≤ (792440115937500 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792440115937500 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G015082E2LogValue.lo = N3.frac (-344444788089) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G015082E2LogValue.hi = N3.frac (-43055598511) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-344444788089 : Int) * (1099511627776 : Int) = (-344444788089 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E2LogValue.lo) = N3.frac (-344444788089) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-43055598511 : Int) * (137438953472 : Int) = (-43055598511 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E2LogValue.hi) = N3.frac (-43055598511) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G015082E2AtanValue.lo = N3.frac (91563308255) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G015082E2AtanValue.hi = N3.frac (2861353383) (17179869184) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-344444788089 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1443956415865 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1443956415865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1208564121671631007148670976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (666085601642676049 : Int) * (-1443956415865 : Int) * (1208564121671631007148670976000 : Int) = (-192359715601448132828263823477 : Int) * 5495913327066005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E2LogValue.lo) - (1 : Rat))) = N3.frac (-192359715601448132828263823477) (1208564121671631007148670976000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (151070515208953875893583872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (792440115937500 : Int) * (91563308255 : Int) * (151070515208953875893583872 : Int) = (18139609652303312703515625 : Int) * 1099182665413201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G015082Y * q11EdgeS004G015082E2AtanValue.lo) = N3.frac (18139609652303312703515625) (151070515208953875893583872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1208564121671631007148670976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (151070515208953875893583872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1208564121671631007148670976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-192359715601448132828263823477 : Int) * 151070515208953875893583872 + (18139609652303312703515625 : Int) * 1208564121671631007148670976000) * (1208564121671631007148670976000 : Int) = (-47242838383021631200138823477 : Int) * 1208564121671631007148670976000 * 151070515208953875893583872 := rfl
  have hBridge57 : ((q11EdgeS004G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082E2AtanValue.lo)) = N3.frac (-47242838383021631200138823477) (1208564121671631007148670976000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-43055598511 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-180494551983 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E2LogValue.hi) - (1 : Rat)) = N3.frac (-180494551983) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (755352576044769379467919360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (666085601642676049 : Int) * (-180494551983 : Int) * (755352576044769379467919360000 : Int) = (-120224822250821822317459555167 : Int) * 5495913327066005000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E2LogValue.hi) - (1 : Rat))) = N3.frac (-120224822250821822317459555167) (755352576044769379467919360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4720953600279808621674496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (792440115937500 : Int) * (2861353383 : Int) * (4720953600279808621674496 : Int) = (566862801640669460390625 : Int) * 1099182665413201 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS004G015082Y * q11EdgeS004G015082E2AtanValue.hi) = N3.frac (566862801640669460390625) (4720953600279808621674496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (755352576044769379467919360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4720953600279808621674496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (755352576044769379467919360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-120224822250821822317459555167 : Int) * 4720953600279808621674496 + (566862801640669460390625 : Int) * 755352576044769379467919360000) * (755352576044769379467919360000 : Int) = (-29526773988314708654959555167 : Int) * 755352576044769379467919360000 * 4720953600279808621674496 := rfl
  have hBridge77 : ((q11EdgeS004G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082E2AtanValue.hi)) = N3.frac (-29526773988314708654959555167) (755352576044769379467919360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1208564121671631007148670976000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-42979970364 : Int) * 1208564121671631007148670976000 ≤ (-47242838383021631200138823477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1165785344509964452097161166848 rfl
  have hInt80 : (-47242838383021631200138823477 : Int) * 1099511627776 < ((-42979970364 : Int)+1) * 1208564121671631007148670976000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42778777161666555051509809151 rfl
  have hBridge81 : (rdn ((q11EdgeS004G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082E2AtanValue.lo))) = N3.frac (-42979970364) 1099511627776 := root129_rdn_cert (-42979970364 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (755352576044769379467919360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-42979970361 : Int)-1) * 755352576044769379467919360000 < (-29526773988314708654959555167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398578198478529385492966801407 rfl
  have hInt84 : (-29526773988314708654959555167 : Int) * 1099511627776 ≤ (-42979970361 : Int) * 755352576044769379467919360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 356774377566239993974952558592 rfl
  have hBridge85 : (rup ((q11EdgeS004G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082E2AtanValue.hi))) = N3.frac (-42979970361) 1099511627776 := root129_rup_cert (-42979970361 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G015082E2.g.lo = N3.frac (-10744992591) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-42979970364 : Int) * 274877906944 = (-10744992591 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082E2AtanValue.lo))) = q11EdgeS004G015082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G015082E2.g.hi = N3.frac (-42979970361) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-42979970361 : Int) * 1099511627776 = (-42979970361 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G015082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082E2AtanValue.hi))) = q11EdgeS004G015082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G015082E2.l.lo = N3.frac (-344444788089) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-344444788089 : Int) * 1099511627776 = (-344444788089 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E2LogValue.lo) = q11EdgeS004G015082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G015082E2.l.hi = N3.frac (-43055598511) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-43055598511 : Int) * 137438953472 = (-43055598511 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082E2LogValue.hi) = q11EdgeS004G015082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G015082E2.a.lo = N3.frac (91563308255) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (91563308255 : Int) * 549755813888 = (91563308255 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G015082E2AtanValue.lo = q11EdgeS004G015082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G015082E2.a.hi = N3.frac (2861353383) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (2861353383 : Int) * 17179869184 = (2861353383 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS004G015082E2AtanValue.hi = q11EdgeS004G015082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G015082E2_exact : edge (q11EdgeS004G015082X - 2) q11EdgeS004G015082Y = q11EdgeS004G015082E2 := by
  rw [q11EdgeS004G015082E2U_exact]
  exact q11EdgeS004G015082E2AtU_exact

end Li2Lean.P0.Q11Data
end
