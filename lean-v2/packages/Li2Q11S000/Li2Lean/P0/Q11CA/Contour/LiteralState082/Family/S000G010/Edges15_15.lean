/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G010.Coordinates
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
def q11EdgeS000G010082E2U : Rat := ((2031302689730748896921 : Rat) / 5000324300190331645000)
def q11EdgeS000G010082E2LogArgument : Rat := ((4134693930447966017855316191489258283280241 : Rat) / 25003243107073929899141173135088406025000000)
def q11EdgeS000G010082E2AtanArgument : Rat := ((2031302689730748896921 : Rat) / 92213410850000000000)
theorem q11EdgeS000G010082E2U_exact : q11EdgeS000G010082X - 2 = q11EdgeS000G010082E2U := by
  have hBridge1 : q11EdgeS000G010082X = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031951290111412186921 : Int) * 1 - (2 : Int) * 5000324300190331645000) * (5000324300190331645000 : Int) = (2031302689730748896921 : Int) * 5000324300190331645000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G010082X - (2 : Rat)) = N3.frac (2031302689730748896921) (5000324300190331645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G010082E2U = N3.frac (2031302689730748896921) (5000324300190331645000) := rfl
  have hInt9 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2031302689730748896921 : Int) * 5000324300190331645000 = (2031302689730748896921 : Int) * 5000324300190331645000 := rfl
  have hBridge12 : (q11EdgeS000G010082X - (2 : Rat)) = q11EdgeS000G010082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G010082E2LogArgument_exact : q11EdgeS000G010082E2U ^ 2 + q11EdgeS000G010082Y ^ 2 = q11EdgeS000G010082E2LogArgument := by
  have hBridge1 : q11EdgeS000G010082E2U = N3.frac (2031302689730748896921) (5000324300190331645000) := rfl
  have hInt2 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2031302689730748896921 : Int) * (2031302689730748896921 : Int) * (25003243107073929899141173135088406025000000 : Int) = (4126190617307375120132816191489258283280241 : Int) * 5000324300190331645000 * 5000324300190331645000 := rfl
  have hBridge6 : (q11EdgeS000G010082E2U * q11EdgeS000G010082E2U) = N3.frac (4126190617307375120132816191489258283280241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E2U ^ 2) = (q11EdgeS000G010082E2U * q11EdgeS000G010082E2U) := pow_two q11EdgeS000G010082E2U
  have hBridge8 : (q11EdgeS000G010082E2U ^ 2) = N3.frac (4126190617307375120132816191489258283280241) (25003243107073929899141173135088406025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt10 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000129724282957195965646925403536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18442682170000000 : Int) * (18442682170000000 : Int) * (1000129724282957195965646925403536241 : Int) = (340132525623635908900000000000000 : Int) * 1000064860038066329 * 1000064860038066329 := rfl
  have hBridge14 : (q11EdgeS000G010082Y * q11EdgeS000G010082Y) = N3.frac (340132525623635908900000000000000) (1000129724282957195965646925403536241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G010082Y ^ 2) = (q11EdgeS000G010082Y * q11EdgeS000G010082Y) := pow_two q11EdgeS000G010082Y
  have hBridge16 : (q11EdgeS000G010082Y ^ 2) = N3.frac (340132525623635908900000000000000) (1000129724282957195965646925403536241) := hBridge15.trans hBridge14
  have hInt17 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000129724282957195965646925403536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4126190617307375120132816191489258283280241 : Int) * 1000129724282957195965646925403536241 + (340132525623635908900000000000000 : Int) * 25003243107073929899141173135088406025000000) * (25003243107073929899141173135088406025000000 : Int) = (4134693930447966017855316191489258283280241 : Int) * 25003243107073929899141173135088406025000000 * 1000129724282957195965646925403536241 := rfl
  have hBridge21 : ((q11EdgeS000G010082E2U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = N3.frac (4134693930447966017855316191489258283280241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G010082E2LogArgument = N3.frac (4134693930447966017855316191489258283280241) (25003243107073929899141173135088406025000000) := rfl
  have hInt23 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4134693930447966017855316191489258283280241 : Int) * 25003243107073929899141173135088406025000000 = (4134693930447966017855316191489258283280241 : Int) * 25003243107073929899141173135088406025000000 := rfl
  have hBridge26 : ((q11EdgeS000G010082E2U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = q11EdgeS000G010082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G010082E2AtanArgument_exact : q11EdgeS000G010082E2U / q11EdgeS000G010082Y = q11EdgeS000G010082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G010082E2U = N3.frac (2031302689730748896921) (5000324300190331645000) := rfl
  have hBridge2 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18442682170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2031302689730748896921 : Int) * 1000064860038066329 * (92213410850000000000 : Int) = (2031302689730748896921 : Int) * 5000324300190331645000 * (18442682170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G010082E2U / q11EdgeS000G010082Y) = N3.frac (2031302689730748896921) (92213410850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G010082E2AtanArgument = N3.frac (2031302689730748896921) (92213410850000000000) := rfl
  have hInt10 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2031302689730748896921 : Int) * 92213410850000000000 = (2031302689730748896921 : Int) * 92213410850000000000 := rfl
  have hBridge13 : (q11EdgeS000G010082E2U / q11EdgeS000G010082Y) = q11EdgeS000G010082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G010082E2LogK : Int := -3
def q11EdgeS000G010082E2LogDown : Rat := ((363644350803 : Rat) / 274877906944)
def q11EdgeS000G010082E2LogUp : Rat := ((1454577403213 : Rat) / 1099511627776)
def q11EdgeS000G010082E2LogY : Rat := ((88766443859 : Rat) / 638522257747)
theorem q11EdgeS000G010082E2LogK_exact : logRed q11EdgeS000G010082E2LogArgument = q11EdgeS000G010082E2LogK := by
  have hBridge1 : q11EdgeS000G010082E2LogArgument = N3.frac (4134693930447966017855316191489258283280241) (25003243107073929899141173135088406025000000) := rfl
  have hInt2 : (25003243107073929899141173135088406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5722674686958089159437289188947196914713361 : Int) * 4134693930447966017855316191489258283280241 + (-946337568801204815718437158085565738714854 : Int) * 25003243107073929899141173135088406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G010082E2LogArgument.num = (4134693930447966017855316191489258283280241 : Int) ∧ q11EdgeS000G010082E2LogArgument.den = (25003243107073929899141173135088406025000000 : Nat) := N3.canonical hInt2 (5722674686958089159437289188947196914713361) (-946337568801204815718437158085565738714854) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4134693930447966017855316191489258283280241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4134693930447966017855316191489258283280241 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4134693930447966017855316191489258283280241 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25003243107073929899141173135088406025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25003243107073929899141173135088406025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25003243107073929899141173135088406025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3125405388384241237392646641886050753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4134693930447966017855316191489258283280241 : Int) * 8 * (3125405388384241237392646641886050753125000 : Int) = (4134693930447966017855316191489258283280241 : Int) * 25003243107073929899141173135088406025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G010082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4134693930447966017855316191489258283280241) (3125405388384241237392646641886050753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3125405388384241237392646641886050753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125405388384241237392646641886050753124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (4134693930447966017855316191489258283280241 : Int) * 3 ≤ (4 : Int) * 3125405388384241237392646641886050753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97539762193066896004637993076428162659277 rfl
  have hBridge43 : (q11EdgeS000G010082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (3125405388384241237392646641886050753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125405388384241237392646641886050753124999 rfl
  have hInt46 : (2 : Int) * 3125405388384241237392646641886050753125000 ≤ (4134693930447966017855316191489258283280241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6153271014575415578780655290695673343590723 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G010082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G010082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G010082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4134693930447966017855316191489258283280241 : Int) - (Nat.log2 25003243107073929899141173135088406025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G010082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G010082E2LogDown_exact : rdn (q11EdgeS000G010082E2LogArgument / pow2z q11EdgeS000G010082E2LogK) = q11EdgeS000G010082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G010082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G010082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G010082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G010082E2LogArgument = N3.frac (4134693930447966017855316191489258283280241) (25003243107073929899141173135088406025000000) := rfl
  have hInt11 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3125405388384241237392646641886050753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4134693930447966017855316191489258283280241 : Int) * 8 * (3125405388384241237392646641886050753125000 : Int) = (4134693930447966017855316191489258283280241 : Int) * 25003243107073929899141173135088406025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G010082E2LogArgument / pow2z q11EdgeS000G010082E2LogK) = N3.frac (4134693930447966017855316191489258283280241) (3125405388384241237392646641886050753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (3125405388384241237392646641886050753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1454577403212 : Int) * 3125405388384241237392646641886050753125000 ≤ (4134693930447966017855316191489258283280241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1648517610869800180999478181749712650074016 rfl
  have hInt19 : (4134693930447966017855316191489258283280241 : Int) * 1099511627776 < ((1454577403212 : Int)+1) * 3125405388384241237392646641886050753125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1476887777514441056393168460136338103050983 rfl
  have hBridge20 : (rdn (q11EdgeS000G010082E2LogArgument / pow2z q11EdgeS000G010082E2LogK)) = N3.frac (1454577403212) 1099511627776 := root129_rdn_cert (1454577403212 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G010082E2LogDown = N3.frac (363644350803) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1454577403212 : Int) * 274877906944 = (363644350803 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G010082E2LogArgument / pow2z q11EdgeS000G010082E2LogK)) = q11EdgeS000G010082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G010082E2LogUp_exact : rup (q11EdgeS000G010082E2LogArgument / pow2z q11EdgeS000G010082E2LogK) = q11EdgeS000G010082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G010082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G010082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G010082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G010082E2LogArgument = N3.frac (4134693930447966017855316191489258283280241) (25003243107073929899141173135088406025000000) := rfl
  have hInt18 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3125405388384241237392646641886050753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4134693930447966017855316191489258283280241 : Int) * 8 * (3125405388384241237392646641886050753125000 : Int) = (4134693930447966017855316191489258283280241 : Int) * 25003243107073929899141173135088406025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G010082E2LogArgument / pow2z q11EdgeS000G010082E2LogK) = N3.frac (4134693930447966017855316191489258283280241) (3125405388384241237392646641886050753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (3125405388384241237392646641886050753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1454577403213 : Int)-1) * 3125405388384241237392646641886050753125000 < (4134693930447966017855316191489258283280241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1648517610869800180999478181749712650074015 rfl
  have hInt26 : (4134693930447966017855316191489258283280241 : Int) * 1099511627776 ≤ (1454577403213 : Int) * 3125405388384241237392646641886050753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1476887777514441056393168460136338103050984 rfl
  have hBridge27 : (rup (q11EdgeS000G010082E2LogArgument / pow2z q11EdgeS000G010082E2LogK)) = N3.frac (1454577403213) 1099511627776 := root129_rup_cert (1454577403213 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G010082E2LogUp = N3.frac (1454577403213) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1454577403213 : Int) * 1099511627776 = (1454577403213 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G010082E2LogArgument / pow2z q11EdgeS000G010082E2LogK)) = q11EdgeS000G010082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G010082E2LogY_exact : logCoordinate q11EdgeS000G010082E2LogDown = q11EdgeS000G010082E2LogY := by
  have hBridge1 : q11EdgeS000G010082E2LogDown = N3.frac (363644350803) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((363644350803 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (88766443859 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G010082E2LogDown - (1 : Rat)) = N3.frac (88766443859) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((363644350803 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (638522257747 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G010082E2LogDown + (1 : Rat)) = N3.frac (638522257747) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88766443859 : Int) * 274877906944 * (638522257747 : Int) = (88766443859 : Int) * 274877906944 * (638522257747 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G010082E2LogDown - (1 : Rat)) / (q11EdgeS000G010082E2LogDown + (1 : Rat))) = N3.frac (88766443859) (638522257747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G010082E2LogDown = ((q11EdgeS000G010082E2LogDown - (1 : Rat)) / (q11EdgeS000G010082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G010082E2LogDown = N3.frac (88766443859) (638522257747) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G010082E2LogY = N3.frac (88766443859) (638522257747) := rfl
  have hInt23 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88766443859 : Int) * 638522257747 = (88766443859 : Int) * 638522257747 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G010082E2LogDown = q11EdgeS000G010082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G010082E2LogH0 : Rat := ((39290278269014404481339719522733745873908485905343579476261390285532337369771203656769208862325051277069788667773937072332 : Rat) / 39035850394363860754774712707436296177143806303783087941629155161582920085054389673563354573358607502629820823292001304785)
def q11EdgeS000G010082E2LogH1 : Rat := ((32289925785415411459938521432945454320679235791243428034548432209494675628099899462126165107761987 : Rat) / 95743999160031672456609500931059479950631413786849292941673563588365293269290626371530101035773865)
def q11EdgeS000G010082E2LogH2 : Rat := ((47624884467468403435207844718203311464517280988935020792220843254439320672 : Rat) / 234833192630528632571675793071296675187875995421015634464057828225046945985)
def q11EdgeS000G010082E2LogH3 : Rat := ((16707849031357162220903743529029481913676900809695 : Rat) / 115195999425242150214154532008908037803776518640133)
def q11EdgeS000G010082E2LogH4 : Rat := ((4555732744019946305983028 : Rat) / 40363356690194303850084891)
def q11EdgeS000G010082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082E2LogP1 : Rat := ((7879481555372998811881 : Rat) / 407710673638326301516009)
def q11EdgeS000G010082E2LogP2 : Rat := ((62086229581463292541645636823574637626758161 : Rat) / 166227993398617821376846366535220833771683288081)
def q11EdgeS000G010082E2LogP3 : Rat := ((489207300829793473359522668717033297593570866691326266586720510841 : Rat) / 67772927166097729457915091795468015927236939515444627550954640180388729)
def q11EdgeS000G010082E2LogP4 : Rat := ((3854699903642167609768766662729949563698107317269186625757117208116811257550906380101921 : Rat) / 27631745789330930001907503876207642121394347413232119175086165537767761405278680049503636662561)
def q11EdgeS000G010082E2LogP5 : Rat := ((30373036792246535485607768437094755147580526826047537345415731876188170699995951704073719109219834112685723401 : Rat) / 11265757689571099784927767015133130209853912353184152364106538286171116907663604523394907524778818904077870367472439049)
def q11EdgeS000G010082E2LogP6 : Rat := ((239323783185172050008225236533769503974822179960488409384264702518316279431633786693204994158478067866442872846883057253523998527281 : Rat) / 4593169656661187614422513907979860402336703996318957462547170778209825698961946281055521083852464620568323123071439805119780525045213550235441)
theorem q11EdgeS000G010082E2LogH6_exact : hsum (q11EdgeS000G010082E2LogY ^ 2) 6 0 = q11EdgeS000G010082E2LogH6 := by
  have hBridge1 : q11EdgeS000G010082E2LogY = N3.frac (88766443859) (638522257747) := rfl
  have hInt2 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88766443859 : Int) * (88766443859 : Int) * (407710673638326301516009 : Int) = (7879481555372998811881 : Int) * 638522257747 * 638522257747 := rfl
  have hBridge6 : (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) = N3.frac (7879481555372998811881) (407710673638326301516009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E2LogY ^ 2) = (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) := pow_two q11EdgeS000G010082E2LogY
  have hBridge8 : (q11EdgeS000G010082E2LogY ^ 2) = N3.frac (7879481555372998811881) (407710673638326301516009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G010082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G010082E2LogH5_exact : hsum (q11EdgeS000G010082E2LogY ^ 2) 5 1 = q11EdgeS000G010082E2LogH5 := by
  have hBridge1 : q11EdgeS000G010082E2LogY = N3.frac (88766443859) (638522257747) := rfl
  have hInt2 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88766443859 : Int) * (88766443859 : Int) * (407710673638326301516009 : Int) = (7879481555372998811881 : Int) * 638522257747 * 638522257747 := rfl
  have hBridge6 : (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) = N3.frac (7879481555372998811881) (407710673638326301516009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E2LogY ^ 2) = (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) := pow_two q11EdgeS000G010082E2LogY
  have hBridge8 : (q11EdgeS000G010082E2LogY ^ 2) = N3.frac (7879481555372998811881) (407710673638326301516009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7879481555372998811881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 407710673638326301516009 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G010082E2LogY ^ 2) * q11EdgeS000G010082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082E2LogY ^ 2) * q11EdgeS000G010082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082E2LogY ^ 2) * q11EdgeS000G010082E2LogH6)) = q11EdgeS000G010082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082E2LogY ^ 2) 5 0 q11EdgeS000G010082E2LogH6 q11EdgeS000G010082E2LogH5 q11EdgeS000G010082E2LogH6_exact hBridge32
theorem q11EdgeS000G010082E2LogH4_exact : hsum (q11EdgeS000G010082E2LogY ^ 2) 4 2 = q11EdgeS000G010082E2LogH4 := by
  have hBridge1 : q11EdgeS000G010082E2LogY = N3.frac (88766443859) (638522257747) := rfl
  have hInt2 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88766443859 : Int) * (88766443859 : Int) * (407710673638326301516009 : Int) = (7879481555372998811881 : Int) * 638522257747 * 638522257747 := rfl
  have hBridge6 : (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) = N3.frac (7879481555372998811881) (407710673638326301516009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E2LogY ^ 2) = (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) := pow_two q11EdgeS000G010082E2LogY
  have hBridge8 : (q11EdgeS000G010082E2LogY ^ 2) = N3.frac (7879481555372998811881) (407710673638326301516009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082E2LogH4 = N3.frac (4555732744019946305983028) (40363356690194303850084891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4484817410021589316676099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7879481555372998811881 : Int) * (1 : Int) * (4484817410021589316676099 : Int) = (7879481555372998811881 : Int) * 407710673638326301516009 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G010082E2LogY ^ 2) * q11EdgeS000G010082E2LogH5) = N3.frac (7879481555372998811881) (4484817410021589316676099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4484817410021589316676099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40363356690194303850084891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4484817410021589316676099 + (7879481555372998811881 : Int) * 9) * (40363356690194303850084891 : Int) = (4555732744019946305983028 : Int) * 9 * 4484817410021589316676099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082E2LogY ^ 2) * q11EdgeS000G010082E2LogH5)) = N3.frac (4555732744019946305983028) (40363356690194303850084891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40363356690194303850084891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40363356690194303850084891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4555732744019946305983028 : Int) * 40363356690194303850084891 = (4555732744019946305983028 : Int) * 40363356690194303850084891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082E2LogY ^ 2) * q11EdgeS000G010082E2LogH5)) = q11EdgeS000G010082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082E2LogY ^ 2) 4 1 q11EdgeS000G010082E2LogH5 q11EdgeS000G010082E2LogH4 q11EdgeS000G010082E2LogH5_exact hBridge32
theorem q11EdgeS000G010082E2LogH3_exact : hsum (q11EdgeS000G010082E2LogY ^ 2) 3 3 = q11EdgeS000G010082E2LogH3 := by
  have hBridge1 : q11EdgeS000G010082E2LogY = N3.frac (88766443859) (638522257747) := rfl
  have hInt2 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88766443859 : Int) * (88766443859 : Int) * (407710673638326301516009 : Int) = (7879481555372998811881 : Int) * 638522257747 * 638522257747 := rfl
  have hBridge6 : (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) = N3.frac (7879481555372998811881) (407710673638326301516009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E2LogY ^ 2) = (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) := pow_two q11EdgeS000G010082E2LogY
  have hBridge8 : (q11EdgeS000G010082E2LogY ^ 2) = N3.frac (7879481555372998811881) (407710673638326301516009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082E2LogH3 = N3.frac (16707849031357162220903743529029481913676900809695) (115195999425242150214154532008908037803776518640133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082E2LogH4 = N3.frac (4555732744019946305983028) (40363356690194303850084891) := rfl
  have hInt19 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40363356690194303850084891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16456571346463164316307790286986862543396645520019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7879481555372998811881 : Int) * (4555732744019946305983028 : Int) * (16456571346463164316307790286986862543396645520019 : Int) = (35896812127713986370850463148945624325750755668 : Int) * 407710673638326301516009 * 40363356690194303850084891 := rfl
  have hBridge23 : ((q11EdgeS000G010082E2LogY ^ 2) * q11EdgeS000G010082E2LogH4) = N3.frac (35896812127713986370850463148945624325750755668) (16456571346463164316307790286986862543396645520019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16456571346463164316307790286986862543396645520019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (115195999425242150214154532008908037803776518640133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16456571346463164316307790286986862543396645520019 + (35896812127713986370850463148945624325750755668 : Int) * 7) * (115195999425242150214154532008908037803776518640133 : Int) = (16707849031357162220903743529029481913676900809695 : Int) * 7 * 16456571346463164316307790286986862543396645520019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082E2LogY ^ 2) * q11EdgeS000G010082E2LogH4)) = N3.frac (16707849031357162220903743529029481913676900809695) (115195999425242150214154532008908037803776518640133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115195999425242150214154532008908037803776518640133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115195999425242150214154532008908037803776518640133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16707849031357162220903743529029481913676900809695 : Int) * 115195999425242150214154532008908037803776518640133 = (16707849031357162220903743529029481913676900809695 : Int) * 115195999425242150214154532008908037803776518640133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082E2LogY ^ 2) * q11EdgeS000G010082E2LogH4)) = q11EdgeS000G010082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082E2LogY ^ 2) 3 2 q11EdgeS000G010082E2LogH4 q11EdgeS000G010082E2LogH3 q11EdgeS000G010082E2LogH4_exact hBridge32
theorem q11EdgeS000G010082E2LogH2_exact : hsum (q11EdgeS000G010082E2LogY ^ 2) 2 4 = q11EdgeS000G010082E2LogH2 := by
  have hBridge1 : q11EdgeS000G010082E2LogY = N3.frac (88766443859) (638522257747) := rfl
  have hInt2 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88766443859 : Int) * (88766443859 : Int) * (407710673638326301516009 : Int) = (7879481555372998811881 : Int) * 638522257747 * 638522257747 := rfl
  have hBridge6 : (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) = N3.frac (7879481555372998811881) (407710673638326301516009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E2LogY ^ 2) = (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) := pow_two q11EdgeS000G010082E2LogY
  have hBridge8 : (q11EdgeS000G010082E2LogY ^ 2) = N3.frac (7879481555372998811881) (407710673638326301516009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082E2LogH2 = N3.frac (47624884467468403435207844718203311464517280988935020792220843254439320672) (234833192630528632571675793071296675187875995421015634464057828225046945985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082E2LogH3 = N3.frac (16707849031357162220903743529029481913676900809695) (115195999425242150214154532008908037803776518640133) := rfl
  have hInt19 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115195999425242150214154532008908037803776518640133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46966638526105726514335158614259335037575199084203126892811565645009389197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7879481555372998811881 : Int) * (16707849031357162220903743529029481913676900809695 : Int) * (46966638526105726514335158614259335037575199084203126892811565645009389197 : Int) = (131649188272535384174537220788795285388416380946378779881855521885986295 : Int) * 407710673638326301516009 * 115195999425242150214154532008908037803776518640133 := rfl
  have hBridge23 : ((q11EdgeS000G010082E2LogY ^ 2) * q11EdgeS000G010082E2LogH3) = N3.frac (131649188272535384174537220788795285388416380946378779881855521885986295) (46966638526105726514335158614259335037575199084203126892811565645009389197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46966638526105726514335158614259335037575199084203126892811565645009389197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (234833192630528632571675793071296675187875995421015634464057828225046945985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46966638526105726514335158614259335037575199084203126892811565645009389197 + (131649188272535384174537220788795285388416380946378779881855521885986295 : Int) * 5) * (234833192630528632571675793071296675187875995421015634464057828225046945985 : Int) = (47624884467468403435207844718203311464517280988935020792220843254439320672 : Int) * 5 * 46966638526105726514335158614259335037575199084203126892811565645009389197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082E2LogY ^ 2) * q11EdgeS000G010082E2LogH3)) = N3.frac (47624884467468403435207844718203311464517280988935020792220843254439320672) (234833192630528632571675793071296675187875995421015634464057828225046945985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (234833192630528632571675793071296675187875995421015634464057828225046945985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (234833192630528632571675793071296675187875995421015634464057828225046945985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47624884467468403435207844718203311464517280988935020792220843254439320672 : Int) * 234833192630528632571675793071296675187875995421015634464057828225046945985 = (47624884467468403435207844718203311464517280988935020792220843254439320672 : Int) * 234833192630528632571675793071296675187875995421015634464057828225046945985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082E2LogY ^ 2) * q11EdgeS000G010082E2LogH3)) = q11EdgeS000G010082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082E2LogY ^ 2) 2 3 q11EdgeS000G010082E2LogH3 q11EdgeS000G010082E2LogH2 q11EdgeS000G010082E2LogH3_exact hBridge32
theorem q11EdgeS000G010082E2LogH1_exact : hsum (q11EdgeS000G010082E2LogY ^ 2) 1 5 = q11EdgeS000G010082E2LogH1 := by
  have hBridge1 : q11EdgeS000G010082E2LogY = N3.frac (88766443859) (638522257747) := rfl
  have hInt2 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88766443859 : Int) * (88766443859 : Int) * (407710673638326301516009 : Int) = (7879481555372998811881 : Int) * 638522257747 * 638522257747 := rfl
  have hBridge6 : (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) = N3.frac (7879481555372998811881) (407710673638326301516009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E2LogY ^ 2) = (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) := pow_two q11EdgeS000G010082E2LogY
  have hBridge8 : (q11EdgeS000G010082E2LogY ^ 2) = N3.frac (7879481555372998811881) (407710673638326301516009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082E2LogH1 = N3.frac (32289925785415411459938521432945454320679235791243428034548432209494675628099899462126165107761987) (95743999160031672456609500931059479950631413786849292941673563588365293269290626371530101035773865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082E2LogH2 = N3.frac (47624884467468403435207844718203311464517280988935020792220843254439320672) (234833192630528632571675793071296675187875995421015634464057828225046945985) := rfl
  have hInt19 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (234833192630528632571675793071296675187875995421015634464057828225046945985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95743999160031672456609500931059479950631413786849292941673563588365293269290626371530101035773865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7879481555372998811881 : Int) * (47624884467468403435207844718203311464517280988935020792220843254439320672 : Int) * (95743999160031672456609500931059479950631413786849292941673563588365293269290626371530101035773865 : Int) = (375259398738187307735354455925627670468764528960330387323911013372911205003024004949464762504032 : Int) * 407710673638326301516009 * 234833192630528632571675793071296675187875995421015634464057828225046945985 := rfl
  have hBridge23 : ((q11EdgeS000G010082E2LogY ^ 2) * q11EdgeS000G010082E2LogH2) = N3.frac (375259398738187307735354455925627670468764528960330387323911013372911205003024004949464762504032) (95743999160031672456609500931059479950631413786849292941673563588365293269290626371530101035773865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95743999160031672456609500931059479950631413786849292941673563588365293269290626371530101035773865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95743999160031672456609500931059479950631413786849292941673563588365293269290626371530101035773865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 95743999160031672456609500931059479950631413786849292941673563588365293269290626371530101035773865 + (375259398738187307735354455925627670468764528960330387323911013372911205003024004949464762504032 : Int) * 3) * (95743999160031672456609500931059479950631413786849292941673563588365293269290626371530101035773865 : Int) = (32289925785415411459938521432945454320679235791243428034548432209494675628099899462126165107761987 : Int) * 3 * 95743999160031672456609500931059479950631413786849292941673563588365293269290626371530101035773865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082E2LogY ^ 2) * q11EdgeS000G010082E2LogH2)) = N3.frac (32289925785415411459938521432945454320679235791243428034548432209494675628099899462126165107761987) (95743999160031672456609500931059479950631413786849292941673563588365293269290626371530101035773865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95743999160031672456609500931059479950631413786849292941673563588365293269290626371530101035773865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95743999160031672456609500931059479950631413786849292941673563588365293269290626371530101035773865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32289925785415411459938521432945454320679235791243428034548432209494675628099899462126165107761987 : Int) * 95743999160031672456609500931059479950631413786849292941673563588365293269290626371530101035773865 = (32289925785415411459938521432945454320679235791243428034548432209494675628099899462126165107761987 : Int) * 95743999160031672456609500931059479950631413786849292941673563588365293269290626371530101035773865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082E2LogY ^ 2) * q11EdgeS000G010082E2LogH2)) = q11EdgeS000G010082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082E2LogY ^ 2) 1 4 q11EdgeS000G010082E2LogH2 q11EdgeS000G010082E2LogH1 q11EdgeS000G010082E2LogH2_exact hBridge32
theorem q11EdgeS000G010082E2LogH0_exact : hsum (q11EdgeS000G010082E2LogY ^ 2) 0 6 = q11EdgeS000G010082E2LogH0 := by
  have hBridge1 : q11EdgeS000G010082E2LogY = N3.frac (88766443859) (638522257747) := rfl
  have hInt2 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88766443859 : Int) * (88766443859 : Int) * (407710673638326301516009 : Int) = (7879481555372998811881 : Int) * 638522257747 * 638522257747 := rfl
  have hBridge6 : (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) = N3.frac (7879481555372998811881) (407710673638326301516009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E2LogY ^ 2) = (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) := pow_two q11EdgeS000G010082E2LogY
  have hBridge8 : (q11EdgeS000G010082E2LogY ^ 2) = N3.frac (7879481555372998811881) (407710673638326301516009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082E2LogH0 = N3.frac (39290278269014404481339719522733745873908485905343579476261390285532337369771203656769208862325051277069788667773937072332) (39035850394363860754774712707436296177143806303783087941629155161582920085054389673563354573358607502629820823292001304785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082E2LogH1 = N3.frac (32289925785415411459938521432945454320679235791243428034548432209494675628099899462126165107761987) (95743999160031672456609500931059479950631413786849292941673563588365293269290626371530101035773865) := rfl
  have hInt19 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95743999160031672456609500931059479950631413786849292941673563588365293269290626371530101035773865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39035850394363860754774712707436296177143806303783087941629155161582920085054389673563354573358607502629820823292001304785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7879481555372998811881 : Int) * (32289925785415411459938521432945454320679235791243428034548432209494675628099899462126165107761987 : Int) * (39035850394363860754774712707436296177143806303783087941629155161582920085054389673563354573358607502629820823292001304785 : Int) = (254427874650543726565006815297449696764679601560491534632235123949417284716813983205854288966443774439967844481935767547 : Int) * 407710673638326301516009 * 95743999160031672456609500931059479950631413786849292941673563588365293269290626371530101035773865 := rfl
  have hBridge23 : ((q11EdgeS000G010082E2LogY ^ 2) * q11EdgeS000G010082E2LogH1) = N3.frac (254427874650543726565006815297449696764679601560491534632235123949417284716813983205854288966443774439967844481935767547) (39035850394363860754774712707436296177143806303783087941629155161582920085054389673563354573358607502629820823292001304785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39035850394363860754774712707436296177143806303783087941629155161582920085054389673563354573358607502629820823292001304785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39035850394363860754774712707436296177143806303783087941629155161582920085054389673563354573358607502629820823292001304785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39035850394363860754774712707436296177143806303783087941629155161582920085054389673563354573358607502629820823292001304785 + (254427874650543726565006815297449696764679601560491534632235123949417284716813983205854288966443774439967844481935767547 : Int) * 1) * (39035850394363860754774712707436296177143806303783087941629155161582920085054389673563354573358607502629820823292001304785 : Int) = (39290278269014404481339719522733745873908485905343579476261390285532337369771203656769208862325051277069788667773937072332 : Int) * 1 * 39035850394363860754774712707436296177143806303783087941629155161582920085054389673563354573358607502629820823292001304785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082E2LogY ^ 2) * q11EdgeS000G010082E2LogH1)) = N3.frac (39290278269014404481339719522733745873908485905343579476261390285532337369771203656769208862325051277069788667773937072332) (39035850394363860754774712707436296177143806303783087941629155161582920085054389673563354573358607502629820823292001304785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39035850394363860754774712707436296177143806303783087941629155161582920085054389673563354573358607502629820823292001304785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39035850394363860754774712707436296177143806303783087941629155161582920085054389673563354573358607502629820823292001304785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39290278269014404481339719522733745873908485905343579476261390285532337369771203656769208862325051277069788667773937072332 : Int) * 39035850394363860754774712707436296177143806303783087941629155161582920085054389673563354573358607502629820823292001304785 = (39290278269014404481339719522733745873908485905343579476261390285532337369771203656769208862325051277069788667773937072332 : Int) * 39035850394363860754774712707436296177143806303783087941629155161582920085054389673563354573358607502629820823292001304785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082E2LogY ^ 2) * q11EdgeS000G010082E2LogH1)) = q11EdgeS000G010082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082E2LogY ^ 2) 0 5 q11EdgeS000G010082E2LogH1 q11EdgeS000G010082E2LogH0 q11EdgeS000G010082E2LogH1_exact hBridge32
theorem q11EdgeS000G010082E2LogP0_exact : (q11EdgeS000G010082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G010082E2LogP0 := by
  have hBridge1 : q11EdgeS000G010082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G010082E2LogP1_exact : (q11EdgeS000G010082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G010082E2LogP1 := by
  have hBridge1 : q11EdgeS000G010082E2LogP1 = N3.frac (7879481555372998811881) (407710673638326301516009) := rfl
  have hBridge2 : q11EdgeS000G010082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082E2LogY = N3.frac (88766443859) (638522257747) := rfl
  have hInt4 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88766443859 : Int) * (88766443859 : Int) * (407710673638326301516009 : Int) = (7879481555372998811881 : Int) * 638522257747 * 638522257747 := rfl
  have hBridge8 : (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) = N3.frac (7879481555372998811881) (407710673638326301516009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E2LogY ^ 2) = (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) := pow_two q11EdgeS000G010082E2LogY
  have hBridge10 : (q11EdgeS000G010082E2LogY ^ 2) = N3.frac (7879481555372998811881) (407710673638326301516009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7879481555372998811881 : Int) * (407710673638326301516009 : Int) = (7879481555372998811881 : Int) * 1 * 407710673638326301516009 := rfl
  have hBridge15 : (q11EdgeS000G010082E2LogP0 * (q11EdgeS000G010082E2LogY ^ 2)) = N3.frac (7879481555372998811881) (407710673638326301516009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7879481555372998811881 : Int) * 407710673638326301516009 = (7879481555372998811881 : Int) * 407710673638326301516009 := rfl
  have hBridge19 : (q11EdgeS000G010082E2LogP0 * (q11EdgeS000G010082E2LogY ^ 2)) = q11EdgeS000G010082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E2LogY ^ 2) 0 q11EdgeS000G010082E2LogP0 q11EdgeS000G010082E2LogP1 q11EdgeS000G010082E2LogP0_exact hBridge19
theorem q11EdgeS000G010082E2LogP2_exact : (q11EdgeS000G010082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G010082E2LogP2 := by
  have hBridge1 : q11EdgeS000G010082E2LogP2 = N3.frac (62086229581463292541645636823574637626758161) (166227993398617821376846366535220833771683288081) := rfl
  have hBridge2 : q11EdgeS000G010082E2LogP1 = N3.frac (7879481555372998811881) (407710673638326301516009) := rfl
  have hBridge3 : q11EdgeS000G010082E2LogY = N3.frac (88766443859) (638522257747) := rfl
  have hInt4 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88766443859 : Int) * (88766443859 : Int) * (407710673638326301516009 : Int) = (7879481555372998811881 : Int) * 638522257747 * 638522257747 := rfl
  have hBridge8 : (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) = N3.frac (7879481555372998811881) (407710673638326301516009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E2LogY ^ 2) = (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) := pow_two q11EdgeS000G010082E2LogY
  have hBridge10 : (q11EdgeS000G010082E2LogY ^ 2) = N3.frac (7879481555372998811881) (407710673638326301516009) := hBridge9.trans hBridge8
  have hInt11 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166227993398617821376846366535220833771683288081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7879481555372998811881 : Int) * (7879481555372998811881 : Int) * (166227993398617821376846366535220833771683288081 : Int) = (62086229581463292541645636823574637626758161 : Int) * 407710673638326301516009 * 407710673638326301516009 := rfl
  have hBridge15 : (q11EdgeS000G010082E2LogP1 * (q11EdgeS000G010082E2LogY ^ 2)) = N3.frac (62086229581463292541645636823574637626758161) (166227993398617821376846366535220833771683288081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166227993398617821376846366535220833771683288081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166227993398617821376846366535220833771683288081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62086229581463292541645636823574637626758161 : Int) * 166227993398617821376846366535220833771683288081 = (62086229581463292541645636823574637626758161 : Int) * 166227993398617821376846366535220833771683288081 := rfl
  have hBridge19 : (q11EdgeS000G010082E2LogP1 * (q11EdgeS000G010082E2LogY ^ 2)) = q11EdgeS000G010082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E2LogY ^ 2) 1 q11EdgeS000G010082E2LogP1 q11EdgeS000G010082E2LogP2 q11EdgeS000G010082E2LogP1_exact hBridge19
theorem q11EdgeS000G010082E2LogP3_exact : (q11EdgeS000G010082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G010082E2LogP3 := by
  have hBridge1 : q11EdgeS000G010082E2LogP3 = N3.frac (489207300829793473359522668717033297593570866691326266586720510841) (67772927166097729457915091795468015927236939515444627550954640180388729) := rfl
  have hBridge2 : q11EdgeS000G010082E2LogP2 = N3.frac (62086229581463292541645636823574637626758161) (166227993398617821376846366535220833771683288081) := rfl
  have hBridge3 : q11EdgeS000G010082E2LogY = N3.frac (88766443859) (638522257747) := rfl
  have hInt4 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88766443859 : Int) * (88766443859 : Int) * (407710673638326301516009 : Int) = (7879481555372998811881 : Int) * 638522257747 * 638522257747 := rfl
  have hBridge8 : (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) = N3.frac (7879481555372998811881) (407710673638326301516009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E2LogY ^ 2) = (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) := pow_two q11EdgeS000G010082E2LogY
  have hBridge10 : (q11EdgeS000G010082E2LogY ^ 2) = N3.frac (7879481555372998811881) (407710673638326301516009) := hBridge9.trans hBridge8
  have hInt11 : (166227993398617821376846366535220833771683288081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (67772927166097729457915091795468015927236939515444627550954640180388729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62086229581463292541645636823574637626758161 : Int) * (7879481555372998811881 : Int) * (67772927166097729457915091795468015927236939515444627550954640180388729 : Int) = (489207300829793473359522668717033297593570866691326266586720510841 : Int) * 166227993398617821376846366535220833771683288081 * 407710673638326301516009 := rfl
  have hBridge15 : (q11EdgeS000G010082E2LogP2 * (q11EdgeS000G010082E2LogY ^ 2)) = N3.frac (489207300829793473359522668717033297593570866691326266586720510841) (67772927166097729457915091795468015927236939515444627550954640180388729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (67772927166097729457915091795468015927236939515444627550954640180388729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (67772927166097729457915091795468015927236939515444627550954640180388729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (489207300829793473359522668717033297593570866691326266586720510841 : Int) * 67772927166097729457915091795468015927236939515444627550954640180388729 = (489207300829793473359522668717033297593570866691326266586720510841 : Int) * 67772927166097729457915091795468015927236939515444627550954640180388729 := rfl
  have hBridge19 : (q11EdgeS000G010082E2LogP2 * (q11EdgeS000G010082E2LogY ^ 2)) = q11EdgeS000G010082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E2LogY ^ 2) 2 q11EdgeS000G010082E2LogP2 q11EdgeS000G010082E2LogP3 q11EdgeS000G010082E2LogP2_exact hBridge19
theorem q11EdgeS000G010082E2LogP4_exact : (q11EdgeS000G010082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G010082E2LogP4 := by
  have hBridge1 : q11EdgeS000G010082E2LogP4 = N3.frac (3854699903642167609768766662729949563698107317269186625757117208116811257550906380101921) (27631745789330930001907503876207642121394347413232119175086165537767761405278680049503636662561) := rfl
  have hBridge2 : q11EdgeS000G010082E2LogP3 = N3.frac (489207300829793473359522668717033297593570866691326266586720510841) (67772927166097729457915091795468015927236939515444627550954640180388729) := rfl
  have hBridge3 : q11EdgeS000G010082E2LogY = N3.frac (88766443859) (638522257747) := rfl
  have hInt4 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88766443859 : Int) * (88766443859 : Int) * (407710673638326301516009 : Int) = (7879481555372998811881 : Int) * 638522257747 * 638522257747 := rfl
  have hBridge8 : (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) = N3.frac (7879481555372998811881) (407710673638326301516009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E2LogY ^ 2) = (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) := pow_two q11EdgeS000G010082E2LogY
  have hBridge10 : (q11EdgeS000G010082E2LogY ^ 2) = N3.frac (7879481555372998811881) (407710673638326301516009) := hBridge9.trans hBridge8
  have hInt11 : (67772927166097729457915091795468015927236939515444627550954640180388729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27631745789330930001907503876207642121394347413232119175086165537767761405278680049503636662561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (489207300829793473359522668717033297593570866691326266586720510841 : Int) * (7879481555372998811881 : Int) * (27631745789330930001907503876207642121394347413232119175086165537767761405278680049503636662561 : Int) = (3854699903642167609768766662729949563698107317269186625757117208116811257550906380101921 : Int) * 67772927166097729457915091795468015927236939515444627550954640180388729 * 407710673638326301516009 := rfl
  have hBridge15 : (q11EdgeS000G010082E2LogP3 * (q11EdgeS000G010082E2LogY ^ 2)) = N3.frac (3854699903642167609768766662729949563698107317269186625757117208116811257550906380101921) (27631745789330930001907503876207642121394347413232119175086165537767761405278680049503636662561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27631745789330930001907503876207642121394347413232119175086165537767761405278680049503636662561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27631745789330930001907503876207642121394347413232119175086165537767761405278680049503636662561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3854699903642167609768766662729949563698107317269186625757117208116811257550906380101921 : Int) * 27631745789330930001907503876207642121394347413232119175086165537767761405278680049503636662561 = (3854699903642167609768766662729949563698107317269186625757117208116811257550906380101921 : Int) * 27631745789330930001907503876207642121394347413232119175086165537767761405278680049503636662561 := rfl
  have hBridge19 : (q11EdgeS000G010082E2LogP3 * (q11EdgeS000G010082E2LogY ^ 2)) = q11EdgeS000G010082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E2LogY ^ 2) 3 q11EdgeS000G010082E2LogP3 q11EdgeS000G010082E2LogP4 q11EdgeS000G010082E2LogP3_exact hBridge19
theorem q11EdgeS000G010082E2LogP5_exact : (q11EdgeS000G010082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G010082E2LogP5 := by
  have hBridge1 : q11EdgeS000G010082E2LogP5 = N3.frac (30373036792246535485607768437094755147580526826047537345415731876188170699995951704073719109219834112685723401) (11265757689571099784927767015133130209853912353184152364106538286171116907663604523394907524778818904077870367472439049) := rfl
  have hBridge2 : q11EdgeS000G010082E2LogP4 = N3.frac (3854699903642167609768766662729949563698107317269186625757117208116811257550906380101921) (27631745789330930001907503876207642121394347413232119175086165537767761405278680049503636662561) := rfl
  have hBridge3 : q11EdgeS000G010082E2LogY = N3.frac (88766443859) (638522257747) := rfl
  have hInt4 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88766443859 : Int) * (88766443859 : Int) * (407710673638326301516009 : Int) = (7879481555372998811881 : Int) * 638522257747 * 638522257747 := rfl
  have hBridge8 : (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) = N3.frac (7879481555372998811881) (407710673638326301516009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E2LogY ^ 2) = (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) := pow_two q11EdgeS000G010082E2LogY
  have hBridge10 : (q11EdgeS000G010082E2LogY ^ 2) = N3.frac (7879481555372998811881) (407710673638326301516009) := hBridge9.trans hBridge8
  have hInt11 : (27631745789330930001907503876207642121394347413232119175086165537767761405278680049503636662561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11265757689571099784927767015133130209853912353184152364106538286171116907663604523394907524778818904077870367472439049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3854699903642167609768766662729949563698107317269186625757117208116811257550906380101921 : Int) * (7879481555372998811881 : Int) * (11265757689571099784927767015133130209853912353184152364106538286171116907663604523394907524778818904077870367472439049 : Int) = (30373036792246535485607768437094755147580526826047537345415731876188170699995951704073719109219834112685723401 : Int) * 27631745789330930001907503876207642121394347413232119175086165537767761405278680049503636662561 * 407710673638326301516009 := rfl
  have hBridge15 : (q11EdgeS000G010082E2LogP4 * (q11EdgeS000G010082E2LogY ^ 2)) = N3.frac (30373036792246535485607768437094755147580526826047537345415731876188170699995951704073719109219834112685723401) (11265757689571099784927767015133130209853912353184152364106538286171116907663604523394907524778818904077870367472439049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11265757689571099784927767015133130209853912353184152364106538286171116907663604523394907524778818904077870367472439049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11265757689571099784927767015133130209853912353184152364106538286171116907663604523394907524778818904077870367472439049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30373036792246535485607768437094755147580526826047537345415731876188170699995951704073719109219834112685723401 : Int) * 11265757689571099784927767015133130209853912353184152364106538286171116907663604523394907524778818904077870367472439049 = (30373036792246535485607768437094755147580526826047537345415731876188170699995951704073719109219834112685723401 : Int) * 11265757689571099784927767015133130209853912353184152364106538286171116907663604523394907524778818904077870367472439049 := rfl
  have hBridge19 : (q11EdgeS000G010082E2LogP4 * (q11EdgeS000G010082E2LogY ^ 2)) = q11EdgeS000G010082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E2LogY ^ 2) 4 q11EdgeS000G010082E2LogP4 q11EdgeS000G010082E2LogP5 q11EdgeS000G010082E2LogP4_exact hBridge19
theorem q11EdgeS000G010082E2LogP6_exact : (q11EdgeS000G010082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G010082E2LogP6 := by
  have hBridge1 : q11EdgeS000G010082E2LogP6 = N3.frac (239323783185172050008225236533769503974822179960488409384264702518316279431633786693204994158478067866442872846883057253523998527281) (4593169656661187614422513907979860402336703996318957462547170778209825698961946281055521083852464620568323123071439805119780525045213550235441) := rfl
  have hBridge2 : q11EdgeS000G010082E2LogP5 = N3.frac (30373036792246535485607768437094755147580526826047537345415731876188170699995951704073719109219834112685723401) (11265757689571099784927767015133130209853912353184152364106538286171116907663604523394907524778818904077870367472439049) := rfl
  have hBridge3 : q11EdgeS000G010082E2LogY = N3.frac (88766443859) (638522257747) := rfl
  have hInt4 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88766443859 : Int) * (88766443859 : Int) * (407710673638326301516009 : Int) = (7879481555372998811881 : Int) * 638522257747 * 638522257747 := rfl
  have hBridge8 : (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) = N3.frac (7879481555372998811881) (407710673638326301516009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E2LogY ^ 2) = (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) := pow_two q11EdgeS000G010082E2LogY
  have hBridge10 : (q11EdgeS000G010082E2LogY ^ 2) = N3.frac (7879481555372998811881) (407710673638326301516009) := hBridge9.trans hBridge8
  have hInt11 : (11265757689571099784927767015133130209853912353184152364106538286171116907663604523394907524778818904077870367472439049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4593169656661187614422513907979860402336703996318957462547170778209825698961946281055521083852464620568323123071439805119780525045213550235441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30373036792246535485607768437094755147580526826047537345415731876188170699995951704073719109219834112685723401 : Int) * (7879481555372998811881 : Int) * (4593169656661187614422513907979860402336703996318957462547170778209825698961946281055521083852464620568323123071439805119780525045213550235441 : Int) = (239323783185172050008225236533769503974822179960488409384264702518316279431633786693204994158478067866442872846883057253523998527281 : Int) * 11265757689571099784927767015133130209853912353184152364106538286171116907663604523394907524778818904077870367472439049 * 407710673638326301516009 := rfl
  have hBridge15 : (q11EdgeS000G010082E2LogP5 * (q11EdgeS000G010082E2LogY ^ 2)) = N3.frac (239323783185172050008225236533769503974822179960488409384264702518316279431633786693204994158478067866442872846883057253523998527281) (4593169656661187614422513907979860402336703996318957462547170778209825698961946281055521083852464620568323123071439805119780525045213550235441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4593169656661187614422513907979860402336703996318957462547170778209825698961946281055521083852464620568323123071439805119780525045213550235441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4593169656661187614422513907979860402336703996318957462547170778209825698961946281055521083852464620568323123071439805119780525045213550235441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (239323783185172050008225236533769503974822179960488409384264702518316279431633786693204994158478067866442872846883057253523998527281 : Int) * 4593169656661187614422513907979860402336703996318957462547170778209825698961946281055521083852464620568323123071439805119780525045213550235441 = (239323783185172050008225236533769503974822179960488409384264702518316279431633786693204994158478067866442872846883057253523998527281 : Int) * 4593169656661187614422513907979860402336703996318957462547170778209825698961946281055521083852464620568323123071439805119780525045213550235441 := rfl
  have hBridge19 : (q11EdgeS000G010082E2LogP5 * (q11EdgeS000G010082E2LogY ^ 2)) = q11EdgeS000G010082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E2LogY ^ 2) 5 q11EdgeS000G010082E2LogP5 q11EdgeS000G010082E2LogP6 q11EdgeS000G010082E2LogP5_exact hBridge19
def q11EdgeS000G010082E2LogPositive : QI := ⟨((-1978672586821 : Rat) / 1099511627776), ((-1978672586787 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G010082E2LogPositive_exact : logPos q11EdgeS000G010082E2LogArgument q11EdgeS000G010082E2LogK = q11EdgeS000G010082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G010082E2LogArgument q11EdgeS000G010082E2LogK q11EdgeS000G010082E2LogDown q11EdgeS000G010082E2LogUp q11EdgeS000G010082E2LogY q11EdgeS000G010082E2LogH0 q11EdgeS000G010082E2LogP6 q11EdgeS000G010082E2LogPositive
    q11EdgeS000G010082E2LogDown_exact q11EdgeS000G010082E2LogUp_exact q11EdgeS000G010082E2LogY_exact q11EdgeS000G010082E2LogH0_exact q11EdgeS000G010082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082E2LogDown = N3.frac (363644350803) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G010082E2LogUp = N3.frac (1454577403213) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G010082E2LogY = N3.frac (88766443859) (638522257747) := rfl
  have hBridge7 : q11EdgeS000G010082E2LogH0 = N3.frac (39290278269014404481339719522733745873908485905343579476261390285532337369771203656769208862325051277069788667773937072332) (39035850394363860754774712707436296177143806303783087941629155161582920085054389673563354573358607502629820823292001304785) := rfl
  have hBridge8 : q11EdgeS000G010082E2LogP6 = N3.frac (239323783185172050008225236533769503974822179960488409384264702518316279431633786693204994158478067866442872846883057253523998527281) (4593169656661187614422513907979860402336703996318957462547170778209825698961946281055521083852464620568323123071439805119780525045213550235441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (363644350803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363644350802 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G010082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (638522257747 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638522257746 rfl
  have hInt15 : (0 : Int) * 638522257747 ≤ (88766443859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88766443859 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G010082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39035850394363860754774712707436296177143806303783087941629155161582920085054389673563354573358607502629820823292001304785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24925259326883332692962277068295514911205248258988828259844499103174104731062002165656795480824035999255206432058482998177388074419395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88766443859 : Int) * (39290278269014404481339719522733745873908485905343579476261390285532337369771203656769208862325051277069788667773937072332 : Int) * (24925259326883332692962277068295514911205248258988828259844499103174104731062002165656795480824035999255206432058482998177388074419395 : Int) = (3487658280170954834655160226121551327321070507020373635685661323989994205062843273073459483797421924395311649802949587634557300209188 : Int) * 638522257747 * 39035850394363860754774712707436296177143806303783087941629155161582920085054389673563354573358607502629820823292001304785 := rfl
  have hBridge21 : (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogH0) = N3.frac (3487658280170954834655160226121551327321070507020373635685661323989994205062843273073459483797421924395311649802949587634557300209188) (24925259326883332692962277068295514911205248258988828259844499103174104731062002165656795480824035999255206432058482998177388074419395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (24925259326883332692962277068295514911205248258988828259844499103174104731062002165656795480824035999255206432058482998177388074419395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24925259326883332692962277068295514911205248258988828259844499103174104731062002165656795480824035999255206432058482998177388074419395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3487658280170954834655160226121551327321070507020373635685661323989994205062843273073459483797421924395311649802949587634557300209188 : Int) * (24925259326883332692962277068295514911205248258988828259844499103174104731062002165656795480824035999255206432058482998177388074419395 : Int) = (6975316560341909669310320452243102654642141014040747271371322647979988410125686546146918967594843848790623299605899175269114600418376 : Int) * 1 * 24925259326883332692962277068295514911205248258988828259844499103174104731062002165656795480824035999255206432058482998177388074419395 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogH0)) = N3.frac (6975316560341909669310320452243102654642141014040747271371322647979988410125686546146918967594843848790623299605899175269114600418376) (24925259326883332692962277068295514911205248258988828259844499103174104731062002165656795480824035999255206432058482998177388074419395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4593169656661187614422513907979860402336703996318957462547170778209825698961946281055521083852464620568323123071439805119780525045213550235441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2932841059386314333387416480110808663905916030216018296122873678789720896200524293616901536721036214175725374813401889539087950620990835352091190736211427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88766443859 : Int) * (239323783185172050008225236533769503974822179960488409384264702518316279431633786693204994158478067866442872846883057253523998527281 : Int) * (2932841059386314333387416480110808663905916030216018296122873678789720896200524293616901536721036214175725374813401889539087950620990835352091190736211427 : Int) = (21243921164230062978311065947001846432227330386970689229828541474087457937373876955149962370746966360149393182593520404833220745181087566417379 : Int) * 638522257747 * 4593169656661187614422513907979860402336703996318957462547170778209825698961946281055521083852464620568323123071439805119780525045213550235441 := rfl
  have hBridge31 : (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogP6) = N3.frac (21243921164230062978311065947001846432227330386970689229828541474087457937373876955149962370746966360149393182593520404833220745181087566417379) (2932841059386314333387416480110808663905916030216018296122873678789720896200524293616901536721036214175725374813401889539087950620990835352091190736211427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (638522257747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (88766443859 : Int) * (88766443859 : Int) * (407710673638326301516009 : Int) = (7879481555372998811881 : Int) * 638522257747 * 638522257747 := rfl
  have hBridge36 : (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) = N3.frac (7879481555372998811881) (407710673638326301516009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G010082E2LogY ^ 2) = (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogY) := pow_two q11EdgeS000G010082E2LogY
  have hBridge38 : (q11EdgeS000G010082E2LogY ^ 2) = N3.frac (7879481555372998811881) (407710673638326301516009) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 407710673638326301516009 - (7879481555372998811881 : Int) * 1) * (407710673638326301516009 : Int) = (399831192082953302704128 : Int) * 1 * 407710673638326301516009 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G010082E2LogY ^ 2)) = N3.frac (399831192082953302704128) (407710673638326301516009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2932841059386314333387416480110808663905916030216018296122873678789720896200524293616901536721036214175725374813401889539087950620990835352091190736211427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (407710673638326301516009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2876160504947911439388606079716115862015902819413253790483958251785089220850065767577584145005395411430227952485646754743855329767342352039826394850525184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (399831192082953302704128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (21243921164230062978311065947001846432227330386970689229828541474087457937373876955149962370746966360149393182593520404833220745181087566417379 : Int) * 407710673638326301516009 * (2876160504947911439388606079716115862015902819413253790483958251785089220850065767577584145005395411430227952485646754743855329767342352039826394850525184 : Int) = (21243921164230062978311065947001846432227330386970689229828541474087457937373876955149962370746966360149393182593520404833220745181087566417379 : Int) * 2932841059386314333387416480110808663905916030216018296122873678789720896200524293616901536721036214175725374813401889539087950620990835352091190736211427 * (399831192082953302704128 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogP6) / ((1 : Rat) - (q11EdgeS000G010082E2LogY ^ 2))) = N3.frac (21243921164230062978311065947001846432227330386970689229828541474087457937373876955149962370746966360149393182593520404833220745181087566417379) (2876160504947911439388606079716115862015902819413253790483958251785089220850065767577584145005395411430227952485646754743855329767342352039826394850525184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2876160504947911439388606079716115862015902819413253790483958251785089220850065767577584145005395411430227952485646754743855329767342352039826394850525184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1438080252473955719694303039858057931007951409706626895241979125892544610425032883788792072502697705715113976242823377371927664883671176019913197425262592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (21243921164230062978311065947001846432227330386970689229828541474087457937373876955149962370746966360149393182593520404833220745181087566417379 : Int) * (1438080252473955719694303039858057931007951409706626895241979125892544610425032883788792072502697705715113976242823377371927664883671176019913197425262592 : Int) = (21243921164230062978311065947001846432227330386970689229828541474087457937373876955149962370746966360149393182593520404833220745181087566417379 : Int) * 1 * 2876160504947911439388606079716115862015902819413253790483958251785089220850065767577584145005395411430227952485646754743855329767342352039826394850525184 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogP6) / ((1 : Rat) - (q11EdgeS000G010082E2LogY ^ 2)))) = N3.frac (21243921164230062978311065947001846432227330386970689229828541474087457937373876955149962370746966360149393182593520404833220745181087566417379) (1438080252473955719694303039858057931007951409706626895241979125892544610425032883788792072502697705715113976242823377371927664883671176019913197425262592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G010082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G010082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G010082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G010082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1454577403213 : Int) * 274877906944 - (363644350803 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G010082E2LogUp - q11EdgeS000G010082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1454577403212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (363644350803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1454577403212 : Int) = (1 : Int) * 1099511627776 * (363644350803 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G010082E2LogUp - q11EdgeS000G010082E2LogDown) / q11EdgeS000G010082E2LogDown) = N3.frac (1) (1454577403212) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (24925259326883332692962277068295514911205248258988828259844499103174104731062002165656795480824035999255206432058482998177388074419395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1438080252473955719694303039858057931007951409706626895241979125892544610425032883788792072502697705715113976242823377371927664883671176019913197425262592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (553660897202472952082306670345352303438061292737051354668161963468629675013637660258684947913538616700318880853487000288192150980213402767666581008726097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6975316560341909669310320452243102654642141014040747271371322647979988410125686546146918967594843848790623299605899175269114600418376 : Int) * 1438080252473955719694303039858057931007951409706626895241979125892544610425032883788792072502697705715113976242823377371927664883671176019913197425262592 - (21243921164230062978311065947001846432227330386970689229828541474087457937373876955149962370746966360149393182593520404833220745181087566417379 : Int) * 24925259326883332692962277068295514911205248258988828259844499103174104731062002165656795480824035999255206432058482998177388074419395) * (553660897202472952082306670345352303438061292737051354668161963468629675013637660258684947913538616700318880853487000288192150980213402767666581008726097920 : Int) = (154941618629458380169762014607671690944169153923623773887422574957663774566932354448710770217028237318905958315264312312554586279830062456949614400314989981 : Int) * 24925259326883332692962277068295514911205248258988828259844499103174104731062002165656795480824035999255206432058482998177388074419395 * 1438080252473955719694303039858057931007951409706626895241979125892544610425032883788792072502697705715113976242823377371927664883671176019913197425262592 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogP6) / ((1 : Rat) - (q11EdgeS000G010082E2LogY ^ 2))))) = N3.frac (154941618629458380169762014607671690944169153923623773887422574957663774566932354448710770217028237318905958315264312312554586279830062456949614400314989981) (553660897202472952082306670345352303438061292737051354668161963468629675013637660258684947913538616700318880853487000288192150980213402767666581008726097920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G010082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (553660897202472952082306670345352303438061292737051354668161963468629675013637660258684947913538616700318880853487000288192150980213402767666581008726097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (52801217766043944557409922632727842658811692498879561869445988032210319043506399179333205024103032751113784871433925656146254632970180775419862843392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((154941618629458380169762014607671690944169153923623773887422574957663774566932354448710770217028237318905958315264312312554586279830062456949614400314989981 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 553660897202472952082306670345352303438061292737051354668161963468629675013637660258684947913538616700318880853487000288192150980213402767666581008726097920) * (52801217766043944557409922632727842658811692498879561869445988032210319043506399179333205024103032751113784871433925656146254632970180775419862843392000000000000000000000 : Int) = (-95020661451062501364390811726860935454244725862544429531280347636683205278059638074637434518526173199229396485943077439596548735829795148873418850349457199318264882419443 : Int) * 553660897202472952082306670345352303438061292737051354668161963468629675013637660258684947913538616700318880853487000288192150980213402767666581008726097920 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogP6) / ((1 : Rat) - (q11EdgeS000G010082E2LogY ^ 2))))) + ((q11EdgeS000G010082E2LogK : Rat) * L2.hi)) = N3.frac (-95020661451062501364390811726860935454244725862544429531280347636683205278059638074637434518526173199229396485943077439596548735829795148873418850349457199318264882419443) (52801217766043944557409922632727842658811692498879561869445988032210319043506399179333205024103032751113784871433925656146254632970180775419862843392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (24925259326883332692962277068295514911205248258988828259844499103174104731062002165656795480824035999255206432058482998177388074419395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1438080252473955719694303039858057931007951409706626895241979125892544610425032883788792072502697705715113976242823377371927664883671176019913197425262592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (553660897202472952082306670345352303438061292737051354668161963468629675013637660258684947913538616700318880853487000288192150980213402767666581008726097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6975316560341909669310320452243102654642141014040747271371322647979988410125686546146918967594843848790623299605899175269114600418376 : Int) * 1438080252473955719694303039858057931007951409706626895241979125892544610425032883788792072502697705715113976242823377371927664883671176019913197425262592 + (21243921164230062978311065947001846432227330386970689229828541474087457937373876955149962370746966360149393182593520404833220745181087566417379 : Int) * 24925259326883332692962277068295514911205248258988828259844499103174104731062002165656795480824035999255206432058482998177388074419395) * (553660897202472952082306670345352303438061292737051354668161963468629675013637660258684947913538616700318880853487000288192150980213402767666581008726097920 : Int) = (154941618645816199466219163100971211723360575676438818285390005664631751501979697060488655472493708344381122412579345063151596991551642430739051826456371811 : Int) * 24925259326883332692962277068295514911205248258988828259844499103174104731062002165656795480824035999255206432058482998177388074419395 * 1438080252473955719694303039858057931007951409706626895241979125892544610425032883788792072502697705715113976242823377371927664883671176019913197425262592 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogP6) / ((1 : Rat) - (q11EdgeS000G010082E2LogY ^ 2))))) = N3.frac (154941618645816199466219163100971211723360575676438818285390005664631751501979697060488655472493708344381122412579345063151596991551642430739051826456371811) (553660897202472952082306670345352303438061292737051354668161963468629675013637660258684947913538616700318880853487000288192150980213402767666581008726097920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (553660897202472952082306670345352303438061292737051354668161963468629675013637660258684947913538616700318880853487000288192150980213402767666581008726097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1454577403212 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (553660897202472952082306670345352303438061292737051354668161963468629675013637660258684947913538616700318880853487000288192150980213402767666581008726097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((154941618645816199466219163100971211723360575676438818285390005664631751501979697060488655472493708344381122412579345063151596991551642430739051826456371811 : Int) * 1454577403212 + (1 : Int) * 553660897202472952082306670345352303438061292737051354668161963468629675013637660258684947913538616700318880853487000288192150980213402767666581008726097920) * (553660897202472952082306670345352303438061292737051354668161963468629675013637660258684947913538616700318880853487000288192150980213402767666581008726097920 : Int) = (154941618646196832972541946701055693818898424547575198321713269506073147817334840561338398315692915849982188473903888323537090433103798553001564593436303971 : Int) * 553660897202472952082306670345352303438061292737051354668161963468629675013637660258684947913538616700318880853487000288192150980213402767666581008726097920 * 1454577403212 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogP6) / ((1 : Rat) - (q11EdgeS000G010082E2LogY ^ 2))))) + ((q11EdgeS000G010082E2LogUp - q11EdgeS000G010082E2LogDown) / q11EdgeS000G010082E2LogDown)) = N3.frac (154941618646196832972541946701055693818898424547575198321713269506073147817334840561338398315692915849982188473903888323537090433103798553001564593436303971) (553660897202472952082306670345352303438061292737051354668161963468629675013637660258684947913538616700318880853487000288192150980213402767666581008726097920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G010082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (553660897202472952082306670345352303438061292737051354668161963468629675013637660258684947913538616700318880853487000288192150980213402767666581008726097920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (52801217766043944557409922632727842658811692498879561869445988032210319043506399179333205024103032751113784871433925656146254632970180775419862843392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((154941618646196832972541946701055693818898424547575198321713269506073147817334840561338398315692915849982188473903888323537090433103798553001564593436303971 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 553660897202472952082306670345352303438061292737051354668161963468629675013637660258684947913538616700318880853487000288192150980213402767666581008726097920) * (52801217766043944557409922632727842658811692498879561869445988032210319043506399179333205024103032751113784871433925656146254632970180775419862843392000000000000000000000 : Int) = (-95020661449466198110793464964681425172588823893112792592746099434681583334165540555427237344100514829034743451505879576868099792135280197461549167459332477953003829045517 : Int) * 553660897202472952082306670345352303438061292737051354668161963468629675013637660258684947913538616700318880853487000288192150980213402767666581008726097920 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogP6) / ((1 : Rat) - (q11EdgeS000G010082E2LogY ^ 2))))) + ((q11EdgeS000G010082E2LogUp - q11EdgeS000G010082E2LogDown) / q11EdgeS000G010082E2LogDown)) + ((q11EdgeS000G010082E2LogK : Rat) * L2.lo)) = N3.frac (-95020661449466198110793464964681425172588823893112792592746099434681583334165540555427237344100514829034743451505879576868099792135280197461549167459332477953003829045517) (52801217766043944557409922632727842658811692498879561869445988032210319043506399179333205024103032751113784871433925656146254632970180775419862843392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (52801217766043944557409922632727842658811692498879561869445988032210319043506399179333205024103032751113784871433925656146254632970180775419862843392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1978672586821 : Int) * 52801217766043944557409922632727842658811692498879561869445988032210319043506399179333205024103032751113784871433925656146254632970180775419862843392000000000000000000000 ≤ (-95020661451062501364390811726860935454244725862544429531280347636683205278059638074637434518526173199229396485943077439596548735829795148873418850349457199318264882419443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27169513097433234974258505298917604890112985284428082425093767224017948188232058453377946132777701382893207536285795285730431237582651993494814476364501643060981878751232 rfl
  have hInt114 : (-95020661451062501364390811726860935454244725862544429531280347636683205278059638074637434518526173199229396485943077439596548735829795148873418850349457199318264882419443 : Int) * 1099511627776 < ((-1978672586821 : Int)+1) * 52801217766043944557409922632727842658811692498879561869445988032210319043506399179333205024103032751113784871433925656146254632970180775419862843392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25631704668610709583151417333810237768698707214451479444352220808192370855274340725955258891325331368220577335148130370415823395387528781925048367027498356939018121248767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogP6) / ((1 : Rat) - (q11EdgeS000G010082E2LogY ^ 2))))) + ((q11EdgeS000G010082E2LogK : Rat) * L2.hi))) = N3.frac (-1978672586821) 1099511627776 := root129_rdn_cert (-1978672586821 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (52801217766043944557409922632727842658811692498879561869445988032210319043506399179333205024103032751113784871433925656146254632970180775419862843392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1978672586787 : Int)-1) * 52801217766043944557409922632727842658811692498879561869445988032210319043506399179333205024103032751113784871433925656146254632970180775419862843392000000000000000000000 < (-95020661449466198110793464964681425172588823893112792592746099434681583334165540555427237344100514829034743451505879576868099792135280197461549167459332477953003829045517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39883315604926730738447561716907804276590456661443040840580767084237927257808210686053612850579780461719512871711347378167933859201070846745309188405127497402774934519807 rfl
  have hInt118 : (-95020661449466198110793464964681425172588823893112792592746099434681583334165540555427237344100514829034743451505879576868099792135280197461549167459332477953003829045517 : Int) * 1099511627776 ≤ (-1978672586787 : Int) * 52801217766043944557409922632727842658811692498879561869445988032210319043506399179333205024103032751113784871433925656146254632970180775419862843392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12917902161117213818962360915820038382221235837436521028865220947972391785698188493279592173523252289394271999722578277978320773769109928674553654986872502597225065480192 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogP6) / ((1 : Rat) - (q11EdgeS000G010082E2LogY ^ 2))))) + ((q11EdgeS000G010082E2LogUp - q11EdgeS000G010082E2LogDown) / q11EdgeS000G010082E2LogDown)) + ((q11EdgeS000G010082E2LogK : Rat) * L2.lo))) = N3.frac (-1978672586787) 1099511627776 := root129_rup_cert (-1978672586787 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G010082E2LogPositive.lo = N3.frac (-1978672586821) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G010082E2LogPositive.hi = N3.frac (-1978672586787) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1978672586821 : Int) * 1099511627776 = (-1978672586821 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogP6) / ((1 : Rat) - (q11EdgeS000G010082E2LogY ^ 2))))) + ((q11EdgeS000G010082E2LogK : Rat) * L2.hi))) = q11EdgeS000G010082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1978672586787 : Int) * 1099511627776 = (-1978672586787 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082E2LogY * q11EdgeS000G010082E2LogP6) / ((1 : Rat) - (q11EdgeS000G010082E2LogY ^ 2))))) + ((q11EdgeS000G010082E2LogUp - q11EdgeS000G010082E2LogDown) / q11EdgeS000G010082E2LogDown)) + ((q11EdgeS000G010082E2LogK : Rat) * L2.lo))) = q11EdgeS000G010082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G010082E2LogValue : QI := ⟨((-1978672586821 : Rat) / 1099511627776), ((-1978672586787 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G010082E2LogValue_exact : logI q11EdgeS000G010082E2LogArgument = q11EdgeS000G010082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G010082E2LogArgument q11EdgeS000G010082E2LogK q11EdgeS000G010082E2LogPositive q11EdgeS000G010082E2LogValue q11EdgeS000G010082E2LogK_exact q11EdgeS000G010082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082E2LogArgument = N3.frac (4134693930447966017855316191489258283280241) (25003243107073929899141173135088406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25003243107073929899141173135088406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25003243107073929899141173135088406024999999 rfl
  have hInt7 : (0 : Int) * 25003243107073929899141173135088406025000000 < (4134693930447966017855316191489258283280241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4134693930447966017855316191489258283280240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G010082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082E2LogPositive.lo = N3.frac (-1978672586821) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G010082E2LogPositive.hi = N3.frac (-1978672586787) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G010082E2LogValue.lo = N3.frac (-1978672586821) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G010082E2LogValue.hi = N3.frac (-1978672586787) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1978672586821 : Int) * 1099511627776 = (-1978672586821 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G010082E2LogPositive.lo = q11EdgeS000G010082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1978672586787 : Int) * 1099511627776 = (-1978672586787 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G010082E2LogPositive.hi = q11EdgeS000G010082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G010082E2AtanMagnitude : Rat := ((2031302689730748896921 : Rat) / 92213410850000000000)
def q11EdgeS000G010082E2AtanReduced : Rat := ((92213410850000000000 : Rat) / 2031302689730748896921)
def q11EdgeS000G010082E2AtanRatio : Rat := ((92213410850000000000 : Rat) / 2031302689730748896921)
def q11EdgeS000G010082E2AtanDown : Rat := ((49913643091 : Rat) / 1099511627776)
def q11EdgeS000G010082E2AtanUp : Rat := ((12478410773 : Rat) / 274877906944)
def q11EdgeS000G010082E2AtanIndex : Nat := 0
theorem q11EdgeS000G010082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G010082E2AtanArgument = q11EdgeS000G010082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G010082E2AtanArgument = N3.frac (2031302689730748896921) (92213410850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (0 : Int) * 92213410850000000000 ≤ (2031302689730748896921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031302689730748896921 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G010082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G010082E2AtanMagnitude = N3.frac (2031302689730748896921) (92213410850000000000) := rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2031302689730748896921 : Int) * 92213410850000000000 = (2031302689730748896921 : Int) * 92213410850000000000 := rfl
  have hBridge11 : q11EdgeS000G010082E2AtanArgument = q11EdgeS000G010082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G010082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G010082E2AtanMagnitude = q11EdgeS000G010082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G010082E2AtanMagnitude = N3.frac (2031302689730748896921) (92213410850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (1 : Int) * 92213410850000000000 < (2031302689730748896921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1939089278880748896920 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G010082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2031302689730748896921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2031302689730748896921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 92213410850000000000 * (2031302689730748896921 : Int) = (92213410850000000000 : Int) * 1 * (2031302689730748896921 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G010082E2AtanMagnitude) = N3.frac (92213410850000000000) (2031302689730748896921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G010082E2AtanReduced = N3.frac (92213410850000000000) (2031302689730748896921) := rfl
  have hInt14 : (2031302689730748896921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2031302689730748896921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (92213410850000000000 : Int) * 2031302689730748896921 = (92213410850000000000 : Int) * 2031302689730748896921 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G010082E2AtanMagnitude) = q11EdgeS000G010082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G010082E2AtanIndex_exact : atIdx q11EdgeS000G010082E2AtanReduced = q11EdgeS000G010082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G010082E2AtanReduced = N3.frac (92213410850000000000) (2031302689730748896921) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2031302689730748896921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2031302689730748896920 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (92213410850000000000 : Int) * 8 < (1 : Int) * 2031302689730748896921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1293595402930748896920 rfl
  have hBridge13 : q11EdgeS000G010082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G010082E2AtanIndex]
theorem q11EdgeS000G010082E2AtanRatio_exact : (q11EdgeS000G010082E2AtanReduced - (q11EdgeS000G010082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G010082E2AtanReduced * ((q11EdgeS000G010082E2AtanIndex : Rat) / 4)) = q11EdgeS000G010082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G010082E2AtanReduced = N3.frac (92213410850000000000) (2031302689730748896921) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G010082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G010082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G010082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G010082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2031302689730748896921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2031302689730748896921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((92213410850000000000 : Int) * 1 - (0 : Int) * 2031302689730748896921) * (2031302689730748896921 : Int) = (92213410850000000000 : Int) * 2031302689730748896921 * 1 := rfl
  have hBridge16 : (q11EdgeS000G010082E2AtanReduced - ((q11EdgeS000G010082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (92213410850000000000) (2031302689730748896921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2031302689730748896921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92213410850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2031302689730748896921 * 1 := rfl
  have hBridge22 : (q11EdgeS000G010082E2AtanReduced * ((q11EdgeS000G010082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G010082E2AtanReduced * ((q11EdgeS000G010082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2031302689730748896921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2031302689730748896921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (92213410850000000000 : Int) * 1 * (2031302689730748896921 : Int) = (92213410850000000000 : Int) * 2031302689730748896921 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082E2AtanReduced - ((q11EdgeS000G010082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082E2AtanReduced * ((q11EdgeS000G010082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (92213410850000000000) (2031302689730748896921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G010082E2AtanRatio = N3.frac (92213410850000000000) (2031302689730748896921) := rfl
  have hInt35 : (2031302689730748896921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2031302689730748896921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (92213410850000000000 : Int) * 2031302689730748896921 = (92213410850000000000 : Int) * 2031302689730748896921 := rfl
  have hBridge38 : ((q11EdgeS000G010082E2AtanReduced - ((q11EdgeS000G010082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082E2AtanReduced * ((q11EdgeS000G010082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G010082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G010082E2AtanDown_exact : rdn q11EdgeS000G010082E2AtanRatio = q11EdgeS000G010082E2AtanDown := by
  have hBridge1 : q11EdgeS000G010082E2AtanRatio = N3.frac (92213410850000000000) (2031302689730748896921) := rfl
  have hInt2 : 0 < (2031302689730748896921 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49913643091 : Int) * 2031302689730748896921 ≤ (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1451648440543257177189 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 < ((49913643091 : Int)+1) * 2031302689730748896921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579654249187491719731 rfl
  have hBridge5 : (rdn q11EdgeS000G010082E2AtanRatio) = N3.frac (49913643091) 1099511627776 := root129_rdn_cert (49913643091 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082E2AtanDown = N3.frac (49913643091) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49913643091 : Int) * 1099511627776 = (49913643091 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G010082E2AtanRatio) = q11EdgeS000G010082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G010082E2AtanUp_exact : rup q11EdgeS000G010082E2AtanRatio = q11EdgeS000G010082E2AtanUp := by
  have hBridge1 : q11EdgeS000G010082E2AtanRatio = N3.frac (92213410850000000000) (2031302689730748896921) := rfl
  have hInt2 : 0 < (2031302689730748896921 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49913643092 : Int)-1) * 2031302689730748896921 < (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1451648440543257177188 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 ≤ (49913643092 : Int) * 2031302689730748896921 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 579654249187491719732 rfl
  have hBridge5 : (rup q11EdgeS000G010082E2AtanRatio) = N3.frac (49913643092) 1099511627776 := root129_rup_cert (49913643092 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082E2AtanUp = N3.frac (12478410773) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49913643092 : Int) * 274877906944 = (12478410773 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G010082E2AtanRatio) = q11EdgeS000G010082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G010082E2AtanH0 : Rat := ((8941357040172852913144432504004238084435898644252226269444645467185781142596528160896403732798815998450070776200799777597933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G010082E2AtanH1 : Rat := ((2464019011752810629994837008790272181555447767645763266957901776674438864331033804582620248802382747 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G010082E2AtanH2 : Rat := ((1222625533714788619939334131376423428230732533774786859034879705546195902493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G010082E2AtanH3 : Rat := ((144457138091127105144751127470593826604288600235055 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G010082E2AtanH4 : Rat := ((13275761669861379333459407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G010082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082E2AtanP1 : Rat := ((2491371766615732034281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G010082E2AtanP2 : Rat := ((6206933279489993567637980958531818559186961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G010082E2AtanP3 : Rat := ((15463778329788964508761689542917128354749533495257703897940210041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G010082E2AtanP4 : Rat := ((38526020736040406604176336568085523811319948248625055272587159139672971140253352415521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G010082E2AtanP5 : Rat := ((95982640341823312769359011102445493562352659897137107177194630498946247243109548628136520428624750528475401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G010082E2AtanP6 : Rat := ((239128440232850776787500755754461183885707405647796345846974220722062748500924766339013990526296114193143224783012454475197221681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G010082E2AtanH6_exact : hsum (-q11EdgeS000G010082E2AtanDown ^ 2) 6 0 = q11EdgeS000G010082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G010082E2AtanDown = N3.frac (49913643091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49913643091 : Int) * (49913643091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2491371766615732034281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E2AtanDown ^ 2) = (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) := pow_two q11EdgeS000G010082E2AtanDown
  have hBridge8 : (q11EdgeS000G010082E2AtanDown ^ 2) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082E2AtanDown ^ 2)) = N3.frac (-2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G010082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G010082E2AtanH5_exact : hsum (-q11EdgeS000G010082E2AtanDown ^ 2) 5 1 = q11EdgeS000G010082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G010082E2AtanDown = N3.frac (49913643091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49913643091 : Int) * (49913643091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2491371766615732034281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E2AtanDown ^ 2) = (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) := pow_two q11EdgeS000G010082E2AtanDown
  have hBridge8 : (q11EdgeS000G010082E2AtanDown ^ 2) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082E2AtanDown ^ 2)) = N3.frac (-2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2491371766615732034281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082E2AtanDown ^ 2)) * q11EdgeS000G010082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082E2AtanDown ^ 2)) * q11EdgeS000G010082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082E2AtanDown ^ 2)) * q11EdgeS000G010082E2AtanH6)) = q11EdgeS000G010082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082E2AtanDown ^ 2) 5 0 q11EdgeS000G010082E2AtanH6 q11EdgeS000G010082E2AtanH5 q11EdgeS000G010082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_415e524d3f79418b : q11EdgeS000G010082E2AtanH4 = N3.frac (13275761669861379333459407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E2AtanH4_exact : hsum (-q11EdgeS000G010082E2AtanDown ^ 2) 4 2 = q11EdgeS000G010082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G010082E2AtanDown = N3.frac (49913643091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49913643091 : Int) * (49913643091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2491371766615732034281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E2AtanDown ^ 2) = (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) := pow_two q11EdgeS000G010082E2AtanDown
  have hBridge8 : (q11EdgeS000G010082E2AtanDown ^ 2) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082E2AtanDown ^ 2)) = N3.frac (-2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082E2AtanH4 = N3.frac (13275761669861379333459407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_415e524d3f79418b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2491371766615732034281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2491371766615732034281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082E2AtanDown ^ 2)) * q11EdgeS000G010082E2AtanH5) = N3.frac (-2491371766615732034281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2491371766615732034281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13275761669861379333459407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082E2AtanDown ^ 2)) * q11EdgeS000G010082E2AtanH5)) = N3.frac (13275761669861379333459407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13275761669861379333459407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13275761669861379333459407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082E2AtanDown ^ 2)) * q11EdgeS000G010082E2AtanH5)) = q11EdgeS000G010082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082E2AtanDown ^ 2) 4 1 q11EdgeS000G010082E2AtanH5 q11EdgeS000G010082E2AtanH4 q11EdgeS000G010082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_10047b345ad4e134 : q11EdgeS000G010082E2AtanH3 = N3.frac (144457138091127105144751127470593826604288600235055) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E2AtanH3_exact : hsum (-q11EdgeS000G010082E2AtanDown ^ 2) 3 3 = q11EdgeS000G010082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G010082E2AtanDown = N3.frac (49913643091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49913643091 : Int) * (49913643091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2491371766615732034281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E2AtanDown ^ 2) = (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) := pow_two q11EdgeS000G010082E2AtanDown
  have hBridge8 : (q11EdgeS000G010082E2AtanDown ^ 2) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082E2AtanDown ^ 2)) = N3.frac (-2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082E2AtanH3 = N3.frac (144457138091127105144751127470593826604288600235055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_10047b345ad4e134
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082E2AtanH4 = N3.frac (13275761669861379333459407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_415e524d3f79418b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2491371766615732034281 : Int) * (13275761669861379333459407 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-33074857804611965344810138331170334521245931367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082E2AtanDown ^ 2)) * q11EdgeS000G010082E2AtanH4) = N3.frac (-33074857804611965344810138331170334521245931367) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-33074857804611965344810138331170334521245931367 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144457138091127105144751127470593826604288600235055 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082E2AtanDown ^ 2)) * q11EdgeS000G010082E2AtanH4)) = N3.frac (144457138091127105144751127470593826604288600235055) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144457138091127105144751127470593826604288600235055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144457138091127105144751127470593826604288600235055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082E2AtanDown ^ 2)) * q11EdgeS000G010082E2AtanH4)) = q11EdgeS000G010082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082E2AtanDown ^ 2) 3 2 q11EdgeS000G010082E2AtanH4 q11EdgeS000G010082E2AtanH3 q11EdgeS000G010082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_01f9812984990eac : q11EdgeS000G010082E2AtanH2 = N3.frac (1222625533714788619939334131376423428230732533774786859034879705546195902493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E2AtanH2_exact : hsum (-q11EdgeS000G010082E2AtanDown ^ 2) 2 4 = q11EdgeS000G010082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G010082E2AtanDown = N3.frac (49913643091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49913643091 : Int) * (49913643091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2491371766615732034281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E2AtanDown ^ 2) = (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) := pow_two q11EdgeS000G010082E2AtanDown
  have hBridge8 : (q11EdgeS000G010082E2AtanDown ^ 2) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082E2AtanDown ^ 2)) = N3.frac (-2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082E2AtanH2 = N3.frac (1222625533714788619939334131376423428230732533774786859034879705546195902493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01f9812984990eac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082E2AtanH3 = N3.frac (144457138091127105144751127470593826604288600235055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_10047b345ad4e134
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2491371766615732034281 : Int) * (144457138091127105144751127470593826604288600235055 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-359896435326344092378207327683820647542761352003415788678678389917920455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082E2AtanDown ^ 2)) * q11EdgeS000G010082E2AtanH3) = N3.frac (-359896435326344092378207327683820647542761352003415788678678389917920455) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-359896435326344092378207327683820647542761352003415788678678389917920455 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222625533714788619939334131376423428230732533774786859034879705546195902493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082E2AtanDown ^ 2)) * q11EdgeS000G010082E2AtanH3)) = N3.frac (1222625533714788619939334131376423428230732533774786859034879705546195902493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222625533714788619939334131376423428230732533774786859034879705546195902493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222625533714788619939334131376423428230732533774786859034879705546195902493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082E2AtanDown ^ 2)) * q11EdgeS000G010082E2AtanH3)) = q11EdgeS000G010082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082E2AtanDown ^ 2) 2 3 q11EdgeS000G010082E2AtanH3 q11EdgeS000G010082E2AtanH2 q11EdgeS000G010082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_002234e53438dab0 : q11EdgeS000G010082E2AtanH1 = N3.frac (2464019011752810629994837008790272181555447767645763266957901776674438864331033804582620248802382747) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E2AtanH1_exact : hsum (-q11EdgeS000G010082E2AtanDown ^ 2) 1 5 = q11EdgeS000G010082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G010082E2AtanDown = N3.frac (49913643091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49913643091 : Int) * (49913643091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2491371766615732034281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E2AtanDown ^ 2) = (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) := pow_two q11EdgeS000G010082E2AtanDown
  have hBridge8 : (q11EdgeS000G010082E2AtanDown ^ 2) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082E2AtanDown ^ 2)) = N3.frac (-2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082E2AtanH1 = N3.frac (2464019011752810629994837008790272181555447767645763266957901776674438864331033804582620248802382747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_002234e53438dab0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082E2AtanH2 = N3.frac (1222625533714788619939334131376423428230732533774786859034879705546195902493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_01f9812984990eac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2491371766615732034281 : Int) * (1222625533714788619939334131376423428230732533774786859034879705546195902493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3046014735840515171413061835560510810675955676170682330931280360224918945606030693900961609362533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082E2AtanDown ^ 2)) * q11EdgeS000G010082E2AtanH2) = N3.frac (-3046014735840515171413061835560510810675955676170682330931280360224918945606030693900961609362533) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3046014735840515171413061835560510810675955676170682330931280360224918945606030693900961609362533 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464019011752810629994837008790272181555447767645763266957901776674438864331033804582620248802382747 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082E2AtanDown ^ 2)) * q11EdgeS000G010082E2AtanH2)) = N3.frac (2464019011752810629994837008790272181555447767645763266957901776674438864331033804582620248802382747) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464019011752810629994837008790272181555447767645763266957901776674438864331033804582620248802382747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464019011752810629994837008790272181555447767645763266957901776674438864331033804582620248802382747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082E2AtanDown ^ 2)) * q11EdgeS000G010082E2AtanH2)) = q11EdgeS000G010082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082E2AtanDown ^ 2) 1 4 q11EdgeS000G010082E2AtanH2 q11EdgeS000G010082E2AtanH1 q11EdgeS000G010082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_278e74ac6c87d37f : q11EdgeS000G010082E2AtanH0 = N3.frac (8941357040172852913144432504004238084435898644252226269444645467185781142596528160896403732798815998450070776200799777597933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E2AtanH0_exact : hsum (-q11EdgeS000G010082E2AtanDown ^ 2) 0 6 = q11EdgeS000G010082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G010082E2AtanDown = N3.frac (49913643091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (49913643091 : Int) * (49913643091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2491371766615732034281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E2AtanDown ^ 2) = (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) := pow_two q11EdgeS000G010082E2AtanDown
  have hBridge8 : (q11EdgeS000G010082E2AtanDown ^ 2) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082E2AtanDown ^ 2)) = N3.frac (-2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082E2AtanH0 = N3.frac (8941357040172852913144432504004238084435898644252226269444645467185781142596528160896403732798815998450070776200799777597933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_278e74ac6c87d37f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082E2AtanH1 = N3.frac (2464019011752810629994837008790272181555447767645763266957901776674438864331033804582620248802382747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_002234e53438dab0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2491371766615732034281 : Int) * (2464019011752810629994837008790272181555447767645763266957901776674438864331033804582620248802382747 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-6138787398285350013327426986198060116531927901033202513589203227562867691826578495317416316861587475333714684770286949907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082E2AtanDown ^ 2)) * q11EdgeS000G010082E2AtanH1) = N3.frac (-6138787398285350013327426986198060116531927901033202513589203227562867691826578495317416316861587475333714684770286949907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-6138787398285350013327426986198060116531927901033202513589203227562867691826578495317416316861587475333714684770286949907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941357040172852913144432504004238084435898644252226269444645467185781142596528160896403732798815998450070776200799777597933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082E2AtanDown ^ 2)) * q11EdgeS000G010082E2AtanH1)) = N3.frac (8941357040172852913144432504004238084435898644252226269444645467185781142596528160896403732798815998450070776200799777597933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941357040172852913144432504004238084435898644252226269444645467185781142596528160896403732798815998450070776200799777597933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941357040172852913144432504004238084435898644252226269444645467185781142596528160896403732798815998450070776200799777597933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082E2AtanDown ^ 2)) * q11EdgeS000G010082E2AtanH1)) = q11EdgeS000G010082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082E2AtanDown ^ 2) 0 5 q11EdgeS000G010082E2AtanH1 q11EdgeS000G010082E2AtanH0 q11EdgeS000G010082E2AtanH1_exact hBridge33
theorem q11EdgeS000G010082E2AtanP0_exact : (q11EdgeS000G010082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G010082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G010082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_663ac815b27adcee : q11EdgeS000G010082E2AtanP1 = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E2AtanP1_exact : (q11EdgeS000G010082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G010082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G010082E2AtanP1 = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_663ac815b27adcee
  have hBridge2 : q11EdgeS000G010082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082E2AtanDown = N3.frac (49913643091) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49913643091 : Int) * (49913643091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2491371766615732034281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E2AtanDown ^ 2) = (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) := pow_two q11EdgeS000G010082E2AtanDown
  have hBridge10 : (q11EdgeS000G010082E2AtanDown ^ 2) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2491371766615732034281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2491371766615732034281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082E2AtanP0 * (q11EdgeS000G010082E2AtanDown ^ 2)) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2491371766615732034281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2491371766615732034281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082E2AtanP0 * (q11EdgeS000G010082E2AtanDown ^ 2)) = q11EdgeS000G010082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E2AtanDown ^ 2) 0 q11EdgeS000G010082E2AtanP0 q11EdgeS000G010082E2AtanP1 q11EdgeS000G010082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7627fe5f3daa8fa3 : q11EdgeS000G010082E2AtanP2 = N3.frac (6206933279489993567637980958531818559186961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E2AtanP2_exact : (q11EdgeS000G010082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G010082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G010082E2AtanP2 = N3.frac (6206933279489993567637980958531818559186961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7627fe5f3daa8fa3
  have hBridge2 : q11EdgeS000G010082E2AtanP1 = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_663ac815b27adcee
  have hBridge3 : q11EdgeS000G010082E2AtanDown = N3.frac (49913643091) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49913643091 : Int) * (49913643091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2491371766615732034281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E2AtanDown ^ 2) = (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) := pow_two q11EdgeS000G010082E2AtanDown
  have hBridge10 : (q11EdgeS000G010082E2AtanDown ^ 2) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2491371766615732034281 : Int) * (2491371766615732034281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6206933279489993567637980958531818559186961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082E2AtanP1 * (q11EdgeS000G010082E2AtanDown ^ 2)) = N3.frac (6206933279489993567637980958531818559186961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6206933279489993567637980958531818559186961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6206933279489993567637980958531818559186961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082E2AtanP1 * (q11EdgeS000G010082E2AtanDown ^ 2)) = q11EdgeS000G010082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E2AtanDown ^ 2) 1 q11EdgeS000G010082E2AtanP1 q11EdgeS000G010082E2AtanP2 q11EdgeS000G010082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0bcaf9febe630ddc : q11EdgeS000G010082E2AtanP3 = N3.frac (15463778329788964508761689542917128354749533495257703897940210041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E2AtanP3_exact : (q11EdgeS000G010082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G010082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G010082E2AtanP3 = N3.frac (15463778329788964508761689542917128354749533495257703897940210041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0bcaf9febe630ddc
  have hBridge2 : q11EdgeS000G010082E2AtanP2 = N3.frac (6206933279489993567637980958531818559186961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7627fe5f3daa8fa3
  have hBridge3 : q11EdgeS000G010082E2AtanDown = N3.frac (49913643091) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49913643091 : Int) * (49913643091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2491371766615732034281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E2AtanDown ^ 2) = (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) := pow_two q11EdgeS000G010082E2AtanDown
  have hBridge10 : (q11EdgeS000G010082E2AtanDown ^ 2) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6206933279489993567637980958531818559186961 : Int) * (2491371766615732034281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (15463778329788964508761689542917128354749533495257703897940210041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082E2AtanP2 * (q11EdgeS000G010082E2AtanDown ^ 2)) = N3.frac (15463778329788964508761689542917128354749533495257703897940210041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15463778329788964508761689542917128354749533495257703897940210041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (15463778329788964508761689542917128354749533495257703897940210041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082E2AtanP2 * (q11EdgeS000G010082E2AtanDown ^ 2)) = q11EdgeS000G010082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E2AtanDown ^ 2) 2 q11EdgeS000G010082E2AtanP2 q11EdgeS000G010082E2AtanP3 q11EdgeS000G010082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ee0d1f6851bfa94d : q11EdgeS000G010082E2AtanP4 = N3.frac (38526020736040406604176336568085523811319948248625055272587159139672971140253352415521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E2AtanP4_exact : (q11EdgeS000G010082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G010082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G010082E2AtanP4 = N3.frac (38526020736040406604176336568085523811319948248625055272587159139672971140253352415521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee0d1f6851bfa94d
  have hBridge2 : q11EdgeS000G010082E2AtanP3 = N3.frac (15463778329788964508761689542917128354749533495257703897940210041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0bcaf9febe630ddc
  have hBridge3 : q11EdgeS000G010082E2AtanDown = N3.frac (49913643091) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49913643091 : Int) * (49913643091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2491371766615732034281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E2AtanDown ^ 2) = (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) := pow_two q11EdgeS000G010082E2AtanDown
  have hBridge10 : (q11EdgeS000G010082E2AtanDown ^ 2) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15463778329788964508761689542917128354749533495257703897940210041 : Int) * (2491371766615732034281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (38526020736040406604176336568085523811319948248625055272587159139672971140253352415521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082E2AtanP3 * (q11EdgeS000G010082E2AtanDown ^ 2)) = N3.frac (38526020736040406604176336568085523811319948248625055272587159139672971140253352415521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38526020736040406604176336568085523811319948248625055272587159139672971140253352415521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (38526020736040406604176336568085523811319948248625055272587159139672971140253352415521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082E2AtanP3 * (q11EdgeS000G010082E2AtanDown ^ 2)) = q11EdgeS000G010082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E2AtanDown ^ 2) 3 q11EdgeS000G010082E2AtanP3 q11EdgeS000G010082E2AtanP4 q11EdgeS000G010082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c3c494f38cde1cd7 : q11EdgeS000G010082E2AtanP5 = N3.frac (95982640341823312769359011102445493562352659897137107177194630498946247243109548628136520428624750528475401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E2AtanP5_exact : (q11EdgeS000G010082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G010082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G010082E2AtanP5 = N3.frac (95982640341823312769359011102445493562352659897137107177194630498946247243109548628136520428624750528475401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c3c494f38cde1cd7
  have hBridge2 : q11EdgeS000G010082E2AtanP4 = N3.frac (38526020736040406604176336568085523811319948248625055272587159139672971140253352415521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ee0d1f6851bfa94d
  have hBridge3 : q11EdgeS000G010082E2AtanDown = N3.frac (49913643091) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49913643091 : Int) * (49913643091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2491371766615732034281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E2AtanDown ^ 2) = (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) := pow_two q11EdgeS000G010082E2AtanDown
  have hBridge10 : (q11EdgeS000G010082E2AtanDown ^ 2) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38526020736040406604176336568085523811319948248625055272587159139672971140253352415521 : Int) * (2491371766615732034281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (95982640341823312769359011102445493562352659897137107177194630498946247243109548628136520428624750528475401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082E2AtanP4 * (q11EdgeS000G010082E2AtanDown ^ 2)) = N3.frac (95982640341823312769359011102445493562352659897137107177194630498946247243109548628136520428624750528475401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95982640341823312769359011102445493562352659897137107177194630498946247243109548628136520428624750528475401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (95982640341823312769359011102445493562352659897137107177194630498946247243109548628136520428624750528475401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082E2AtanP4 * (q11EdgeS000G010082E2AtanDown ^ 2)) = q11EdgeS000G010082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E2AtanDown ^ 2) 4 q11EdgeS000G010082E2AtanP4 q11EdgeS000G010082E2AtanP5 q11EdgeS000G010082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a184d9d4826ca5cc : q11EdgeS000G010082E2AtanP6 = N3.frac (239128440232850776787500755754461183885707405647796345846974220722062748500924766339013990526296114193143224783012454475197221681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G010082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E2AtanP6_exact : (q11EdgeS000G010082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G010082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G010082E2AtanP6 = N3.frac (239128440232850776787500755754461183885707405647796345846974220722062748500924766339013990526296114193143224783012454475197221681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a184d9d4826ca5cc
  have hBridge2 : q11EdgeS000G010082E2AtanP5 = N3.frac (95982640341823312769359011102445493562352659897137107177194630498946247243109548628136520428624750528475401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c3c494f38cde1cd7
  have hBridge3 : q11EdgeS000G010082E2AtanDown = N3.frac (49913643091) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (49913643091 : Int) * (49913643091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2491371766615732034281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E2AtanDown ^ 2) = (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanDown) := pow_two q11EdgeS000G010082E2AtanDown
  have hBridge10 : (q11EdgeS000G010082E2AtanDown ^ 2) = N3.frac (2491371766615732034281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95982640341823312769359011102445493562352659897137107177194630498946247243109548628136520428624750528475401 : Int) * (2491371766615732034281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (239128440232850776787500755754461183885707405647796345846974220722062748500924766339013990526296114193143224783012454475197221681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082E2AtanP5 * (q11EdgeS000G010082E2AtanDown ^ 2)) = N3.frac (239128440232850776787500755754461183885707405647796345846974220722062748500924766339013990526296114193143224783012454475197221681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (239128440232850776787500755754461183885707405647796345846974220722062748500924766339013990526296114193143224783012454475197221681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (239128440232850776787500755754461183885707405647796345846974220722062748500924766339013990526296114193143224783012454475197221681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082E2AtanP5 * (q11EdgeS000G010082E2AtanDown ^ 2)) = q11EdgeS000G010082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E2AtanDown ^ 2) 5 q11EdgeS000G010082E2AtanP5 q11EdgeS000G010082E2AtanP6 q11EdgeS000G010082E2AtanP5_exact hBridge19
def q11EdgeS000G010082E2AtanSeries : QI := ⟨((539538399812021053354311139712269727916134973070873901882268471643136486826330136866420632210188140454857974919224885396646652319562540131940354645990283069273 : Rat) / (3465 * 2 ^ 520)), ((539538399822837918443840461834158311533645408878993867288735171466130749446117318627150475638740594062175833957557723677285511157126201006619646654905079904423 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS000G010082E2AtanShifted : QI := ⟨((539538399812021053354311139712269727916134973070873901882268471643136486826330136866420632210188140454857974919224885396646652319562540131940354645990283069273 : Rat) / (3465 * 2 ^ 520)), ((539538399822837918443840461834158311533645408878993867288735171466130749446117318627150475638740594062175833957557723677285511157126201006619646654905079904423 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS000G010082E2AtanPositive : QI := ⟨((346037936760719075347700015604285933382760530776372935880343855609411037603325846831548044819244888117741292151710800252237016902712895031928923741192033324526991377508526389 : Rat) / (66089630126953125 * 2 ^ 520)), ((346037936760925390677232555579505087555153207158059385582627012635901928978460633847003760213355274950146945760520513393928791044691966912411136975711273556273215256751838923 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS000G010082E2AtanValue : QI := ⟨((838614714169 : Rat) / 549755813888), ((419307357085 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_3ab60bcdd7caa79a : q11EdgeS000G010082E2AtanSeries.lo = N3.frac (539538399812021053354311139712269727916134973070873901882268471643136486826330136866420632210188140454857974919224885396646652319562540131940354645990283069273) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7145dc0f7934806 : q11EdgeS000G010082E2AtanSeries.hi = N3.frac (539538399822837918443840461834158311533645408878993867288735171466130749446117318627150475638740594062175833957557723677285511157126201006619646654905079904423) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E2AtanSeries_exact : atser q11EdgeS000G010082E2AtanRatio = q11EdgeS000G010082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G010082E2AtanRatio q11EdgeS000G010082E2AtanDown q11EdgeS000G010082E2AtanUp q11EdgeS000G010082E2AtanH0 q11EdgeS000G010082E2AtanP6 q11EdgeS000G010082E2AtanSeries
    q11EdgeS000G010082E2AtanDown_exact q11EdgeS000G010082E2AtanUp_exact q11EdgeS000G010082E2AtanH0_exact q11EdgeS000G010082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082E2AtanDown = N3.frac (49913643091) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G010082E2AtanUp = N3.frac (12478410773) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G010082E2AtanH0 = N3.frac (8941357040172852913144432504004238084435898644252226269444645467185781142596528160896403732798815998450070776200799777597933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_278e74ac6c87d37f
  have hBridge7 : q11EdgeS000G010082E2AtanP6 = N3.frac (239128440232850776787500755754461183885707405647796345846974220722062748500924766339013990526296114193143224783012454475197221681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a184d9d4826ca5cc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (49913643091 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49913643091 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G010082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (49913643091 : Int) * (8941357040172852913144432504004238084435898644252226269444645467185781142596528160896403732798815998450070776200799777597933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (446295704052387929253930826538606968097922966997056400595234432630142032141601283638713718544360232254017641906976057047775405061330903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanH0) = N3.frac (446295704052387929253930826538606968097922966997056400595234432630142032141601283638713718544360232254017641906976057047775405061330903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (49913643091 : Int) * (239128440232850776787500755754461183885707405647796345846974220722062748500924766339013990526296114193143224783012454475197221681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11935771618690038606033420272620939963484519981559664457259871355398896337981654070488115031985199494016730361264069572482879834820241055971 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanP6) = N3.frac (11935771618690038606033420272620939963484519981559664457259871355398896337981654070488115031985199494016730361264069572482879834820241055971) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11935771618690038606033420272620939963484519981559664457259871355398896337981654070488115031985199494016730361264069572482879834820241055971 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (918136278360772200464109251740072304883424613966128035173836258107607410613973390037547310152707653385902335481851505575606141140018542767 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanP6) / (13 : Rat)) = N3.frac (918136278360772200464109251740072304883424613966128035173836258107607410613973390037547310152707653385902335481851505575606141140018542767) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((446295704052387929253930826538606968097922966997056400595234432630142032141601283638713718544360232254017641906976057047775405061330903 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (918136278360772200464109251740072304883424613966128035173836258107607410613973390037547310152707653385902335481851505575606141140018542767 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (539538399812021053354311139712269727916134973070873901882268471643136486826330136866420632210188140454857974919224885396646652319562540131940354645990283069273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanH0) - ((q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanP6) / (13 : Rat))) = N3.frac (539538399812021053354311139712269727916134973070873901882268471643136486826330136866420632210188140454857974919224885396646652319562540131940354645990283069273) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((446295704052387929253930826538606968097922966997056400595234432630142032141601283638713718544360232254017641906976057047775405061330903 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (918136278360772200464109251740072304883424613966128035173836258107607410613973390037547310152707653385902335481851505575606141140018542767 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (539538399812021059716995548752421077132412087629574974724401046428403770581015405552139987765023733415060834277488923360949837208793473770890912746318784444583 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanH0) + ((q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanP6) / (13 : Rat))) = N3.frac (539538399812021059716995548752421077132412087629574974724401046428403770581015405552139987765023733415060834277488923360949837208793473770890912746318784444583) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12478410773 : Int) * 1099511627776 - (49913643091 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G010082E2AtanUp - q11EdgeS000G010082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((539538399812021059716995548752421077132412087629574974724401046428403770581015405552139987765023733415060834277488923360949837208793473770890912746318784444583 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (539538399822837918443840461834158311533645408878993867288735171466130749446117318627150475638740594062175833957557723677285511157126201006619646654905079904423 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanH0) + ((q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G010082E2AtanUp - q11EdgeS000G010082E2AtanDown)) = N3.frac (539538399822837918443840461834158311533645408878993867288735171466130749446117318627150475638740594062175833957557723677285511157126201006619646654905079904423) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G010082E2AtanSeries.lo = N3.frac (539538399812021053354311139712269727916134973070873901882268471643136486826330136866420632210188140454857974919224885396646652319562540131940354645990283069273) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ab60bcdd7caa79a
  have hBridge52 : q11EdgeS000G010082E2AtanSeries.hi = N3.frac (539538399822837918443840461834158311533645408878993867288735171466130749446117318627150475638740594062175833957557723677285511157126201006619646654905079904423) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7145dc0f7934806
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (539538399812021053354311139712269727916134973070873901882268471643136486826330136866420632210188140454857974919224885396646652319562540131940354645990283069273 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (539538399812021053354311139712269727916134973070873901882268471643136486826330136866420632210188140454857974919224885396646652319562540131940354645990283069273 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanH0) - ((q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanP6) / (13 : Rat))) = q11EdgeS000G010082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (539538399822837918443840461834158311533645408878993867288735171466130749446117318627150475638740594062175833957557723677285511157126201006619646654905079904423 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (539538399822837918443840461834158311533645408878993867288735171466130749446117318627150475638740594062175833957557723677285511157126201006619646654905079904423 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanH0) + ((q11EdgeS000G010082E2AtanDown * q11EdgeS000G010082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G010082E2AtanUp - q11EdgeS000G010082E2AtanDown)) = q11EdgeS000G010082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4408287d6b0104e4 : q11EdgeS000G010082E2AtanShifted.lo = N3.frac (539538399812021053354311139712269727916134973070873901882268471643136486826330136866420632210188140454857974919224885396646652319562540131940354645990283069273) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4dbc3d1b7f9a4292 : q11EdgeS000G010082E2AtanShifted.hi = N3.frac (539538399822837918443840461834158311533645408878993867288735171466130749446117318627150475638740594062175833957557723677285511157126201006619646654905079904423) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E2AtanShifted_exact : atanS q11EdgeS000G010082E2AtanReduced = q11EdgeS000G010082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G010082E2AtanReduced q11EdgeS000G010082E2AtanRatio q11EdgeS000G010082E2AtanIndex q11EdgeS000G010082E2AtanSeries q11EdgeS000G010082E2AtanShifted
    q11EdgeS000G010082E2AtanIndex_exact q11EdgeS000G010082E2AtanRatio_exact q11EdgeS000G010082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082E2AtanSeries.lo = N3.frac (539538399812021053354311139712269727916134973070873901882268471643136486826330136866420632210188140454857974919224885396646652319562540131940354645990283069273) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ab60bcdd7caa79a
  have hBridge5 : q11EdgeS000G010082E2AtanSeries.hi = N3.frac (539538399822837918443840461834158311533645408878993867288735171466130749446117318627150475638740594062175833957557723677285511157126201006619646654905079904423) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7145dc0f7934806
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (539538399812021053354311139712269727916134973070873901882268471643136486826330136866420632210188140454857974919224885396646652319562540131940354645990283069273 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (539538399812021053354311139712269727916134973070873901882268471643136486826330136866420632210188140454857974919224885396646652319562540131940354645990283069273 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G010082E2AtanSeries.lo) = N3.frac (539538399812021053354311139712269727916134973070873901882268471643136486826330136866420632210188140454857974919224885396646652319562540131940354645990283069273) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (539538399822837918443840461834158311533645408878993867288735171466130749446117318627150475638740594062175833957557723677285511157126201006619646654905079904423 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (539538399822837918443840461834158311533645408878993867288735171466130749446117318627150475638740594062175833957557723677285511157126201006619646654905079904423 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G010082E2AtanSeries.hi) = N3.frac (539538399822837918443840461834158311533645408878993867288735171466130749446117318627150475638740594062175833957557723677285511157126201006619646654905079904423) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G010082E2AtanShifted.lo = N3.frac (539538399812021053354311139712269727916134973070873901882268471643136486826330136866420632210188140454857974919224885396646652319562540131940354645990283069273) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4408287d6b0104e4
  have hBridge17 : q11EdgeS000G010082E2AtanShifted.hi = N3.frac (539538399822837918443840461834158311533645408878993867288735171466130749446117318627150475638740594062175833957557723677285511157126201006619646654905079904423) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dbc3d1b7f9a4292
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (539538399812021053354311139712269727916134973070873901882268471643136486826330136866420632210188140454857974919224885396646652319562540131940354645990283069273 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (539538399812021053354311139712269727916134973070873901882268471643136486826330136866420632210188140454857974919224885396646652319562540131940354645990283069273 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G010082E2AtanSeries.lo) = q11EdgeS000G010082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (539538399822837918443840461834158311533645408878993867288735171466130749446117318627150475638740594062175833957557723677285511157126201006619646654905079904423 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (539538399822837918443840461834158311533645408878993867288735171466130749446117318627150475638740594062175833957557723677285511157126201006619646654905079904423 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G010082E2AtanSeries.hi) = q11EdgeS000G010082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G010082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d3aa5a2aa897a47d : q11EdgeS000G010082E2AtanPositive.lo = N3.frac (346037936760719075347700015604285933382760530776372935880343855609411037603325846831548044819244888117741292151710800252237016902712895031928923741192033324526991377508526389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_806b8a17762cce0a : q11EdgeS000G010082E2AtanPositive.hi = N3.frac (346037936760925390677232555579505087555153207158059385582627012635901928978460633847003760213355274950146945760520513393928791044691966912411136975711273556273215256751838923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E2AtanPositive_exact : atanP q11EdgeS000G010082E2AtanMagnitude = q11EdgeS000G010082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G010082E2AtanMagnitude q11EdgeS000G010082E2AtanReduced q11EdgeS000G010082E2AtanShifted q11EdgeS000G010082E2AtanPositive
    q11EdgeS000G010082E2AtanReduced_exact q11EdgeS000G010082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082E2AtanMagnitude = N3.frac (2031302689730748896921) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (1 : Int) * 92213410850000000000 < (2031302689730748896921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1939089278880748896920 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G010082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G010082E2AtanShifted.lo = N3.frac (539538399812021053354311139712269727916134973070873901882268471643136486826330136866420632210188140454857974919224885396646652319562540131940354645990283069273) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4408287d6b0104e4
  have hBridge24 : q11EdgeS000G010082E2AtanShifted.hi = N3.frac (539538399822837918443840461834158311533645408878993867288735171466130749446117318627150475638740594062175833957557723677285511157126201006619646654905079904423) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dbc3d1b7f9a4292
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (539538399822837918443840461834158311533645408878993867288735171466130749446117318627150475638740594062175833957557723677285511157126201006619646654905079904423 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (346037936760719075347700015604285933382760530776372935880343855609411037603325846831548044819244888117741292151710800252237016902712895031928923741192033324526991377508526389 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082E2AtanShifted.hi) = N3.frac (346037936760719075347700015604285933382760530776372935880343855609411037603325846831548044819244888117741292151710800252237016902712895031928923741192033324526991377508526389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (539538399812021053354311139712269727916134973070873901882268471643136486826330136866420632210188140454857974919224885396646652319562540131940354645990283069273 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (346037936760925390677232555579505087555153207158059385582627012635901928978460633847003760213355274950146945760520513393928791044691966912411136975711273556273215256751838923 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082E2AtanShifted.lo) = N3.frac (346037936760925390677232555579505087555153207158059385582627012635901928978460633847003760213355274950146945760520513393928791044691966912411136975711273556273215256751838923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G010082E2AtanPositive.lo = N3.frac (346037936760719075347700015604285933382760530776372935880343855609411037603325846831548044819244888117741292151710800252237016902712895031928923741192033324526991377508526389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3aa5a2aa897a47d
  have hBridge46 : q11EdgeS000G010082E2AtanPositive.hi = N3.frac (346037936760925390677232555579505087555153207158059385582627012635901928978460633847003760213355274950146945760520513393928791044691966912411136975711273556273215256751838923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_806b8a17762cce0a
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (346037936760719075347700015604285933382760530776372935880343855609411037603325846831548044819244888117741292151710800252237016902712895031928923741192033324526991377508526389 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (346037936760719075347700015604285933382760530776372935880343855609411037603325846831548044819244888117741292151710800252237016902712895031928923741192033324526991377508526389 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082E2AtanShifted.hi) = q11EdgeS000G010082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (346037936760925390677232555579505087555153207158059385582627012635901928978460633847003760213355274950146945760520513393928791044691966912411136975711273556273215256751838923 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (346037936760925390677232555579505087555153207158059385582627012635901928978460633847003760213355274950146945760520513393928791044691966912411136975711273556273215256751838923 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082E2AtanShifted.lo) = q11EdgeS000G010082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G010082E2AtanValue_exact : atanI q11EdgeS000G010082E2AtanArgument = q11EdgeS000G010082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G010082E2AtanArgument q11EdgeS000G010082E2AtanMagnitude q11EdgeS000G010082E2AtanPositive q11EdgeS000G010082E2AtanValue
    q11EdgeS000G010082E2AtanMagnitude_exact q11EdgeS000G010082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082E2AtanArgument = N3.frac (2031302689730748896921) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (0 : Int) * 92213410850000000000 ≤ (2031302689730748896921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031302689730748896921 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G010082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082E2AtanPositive.lo = N3.frac (346037936760719075347700015604285933382760530776372935880343855609411037603325846831548044819244888117741292151710800252237016902712895031928923741192033324526991377508526389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3aa5a2aa897a47d
  have hBridge10 : q11EdgeS000G010082E2AtanPositive.hi = N3.frac (346037936760925390677232555579505087555153207158059385582627012635901928978460633847003760213355274950146945760520513393928791044691966912411136975711273556273215256751838923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_806b8a17762cce0a
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1677229428338 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (346037936760719075347700015604285933382760530776372935880343855609411037603325846831548044819244888117741292151710800252237016902712895031928923741192033324526991377508526389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29112561808023075512704781634622730391004507666141510683846999010010591621384792420421002604583287761597365987304527440987841338518498309063884281808956332316365288441380864 rfl
  have hInt13 : (346037936760719075347700015604285933382760530776372935880343855609411037603325846831548044819244888117741292151710800252237016902712895031928923741192033324526991377508526389 : Int) * 1099511627776 < ((1677229428338 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 197733407319179556079209264355529890857608786124642879227345092799051480469459154232989614793601870328959081222735385479950914540111359429531782680134800467683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS000G010082E2AtanPositive.lo) = N3.frac (1677229428338) 1099511627776 := root129_rdn_cert (1677229428338 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1677229428340 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (346037936760925390677232555579505087555153207158059385582627012635901928978460633847003760213355274950146945760520513393928791044691966912411136975711273556273215256751838923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29112696490285317233793642065843838231649402075061686637866836312597242297323349187903174733774835038617349038406131836804142894596237871848077317943287940452188709084725247 rfl
  have hInt17 : (346037936760925390677232555579505087555153207158059385582627012635901928978460633847003760213355274950146945760520513393928791044691966912411136975711273556273215256751838923 : Int) * 1099511627776 ≤ (1677229428340 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 197733272636917314358120403924308783016963891715722703273325255496464829793520597465507442664410323051939098171633781084134612984033619866747589644000468859547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS000G010082E2AtanPositive.hi) = N3.frac (1677229428340) 1099511627776 := root129_rup_cert (1677229428340 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G010082E2AtanValue.lo = N3.frac (838614714169) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G010082E2AtanValue.hi = N3.frac (419307357085) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1677229428338 : Int) * 549755813888 = (838614714169 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G010082E2AtanPositive.lo) = q11EdgeS000G010082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1677229428340 : Int) * 274877906944 = (419307357085 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G010082E2AtanPositive.hi) = q11EdgeS000G010082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G010082E2 : EV := ⟨⟨((-817630839309 : Rat) / 1099511627776), ((-817630839301 : Rat) / 1099511627776)⟩, ⟨((-1978672586821 : Rat) / 2199023255552), ((-1978672586787 : Rat) / 2199023255552)⟩, ⟨((838614714169 : Rat) / 549755813888), ((419307357085 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G010082E2AtU_exact : edge q11EdgeS000G010082E2U q11EdgeS000G010082Y = q11EdgeS000G010082E2 := by
  refine q11Edge082_exact q11EdgeS000G010082E2U q11EdgeS000G010082Y q11EdgeS000G010082E2LogArgument q11EdgeS000G010082E2AtanArgument q11EdgeS000G010082E2LogValue q11EdgeS000G010082E2AtanValue q11EdgeS000G010082E2
    q11EdgeS000G010082E2LogArgument_exact q11EdgeS000G010082E2AtanArgument_exact q11EdgeS000G010082E2LogValue_exact q11EdgeS000G010082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082E2U = N3.frac (2031302689730748896921) (5000324300190331645000) := rfl
  have hBridge5 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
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
  have hInt17 : 0 < (5000324300190331645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000324300190331644999 rfl
  have hInt18 : (0 : Int) * 5000324300190331645000 ≤ (2031302689730748896921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031302689730748896921 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G010082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000064860038066329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000064860038066328 rfl
  have hInt22 : (0 : Int) * 1000064860038066329 ≤ (18442682170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18442682170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G010082E2LogValue.lo = N3.frac (-1978672586821) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G010082E2LogValue.hi = N3.frac (-1978672586787) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1978672586821 : Int) * (2199023255552 : Int) = (-1978672586821 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E2LogValue.lo) = N3.frac (-1978672586821) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1978672586787 : Int) * (2199023255552 : Int) = (-1978672586787 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E2LogValue.hi) = N3.frac (-1978672586787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G010082E2AtanValue.lo = N3.frac (838614714169) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G010082E2AtanValue.hi = N3.frac (419307357085) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1978672586821 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4177695842373 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4177695842373) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2031302689730748896921 : Int) * (-4177695842373 : Int) * (10995829421420319227222467543040000 : Int) = (-8486164801489241669482517641033533 : Int) * 5000324300190331645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E2LogValue.lo) - (1 : Rat))) = N3.frac (-8486164801489241669482517641033533) (10995829421420319227222467543040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295245867742312198133776384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18442682170000000 : Int) * (838614714169 : Int) * (4295245867742312198133776384 : Int) = (120830504972689552083828125 : Int) * 1000064860038066329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G010082Y * q11EdgeS000G010082E2AtanValue.lo) = N3.frac (120830504972689552083828125) (4295245867742312198133776384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295245867742312198133776384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8486164801489241669482517641033533 : Int) * 4295245867742312198133776384 + (120830504972689552083828125 : Int) * 10995829421420319227222467543040000) * (10995829421420319227222467543040000 : Int) = (-8176838708759156416147917641033533 : Int) * 10995829421420319227222467543040000 * 4295245867742312198133776384 := rfl
  have hBridge57 : ((q11EdgeS000G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082E2AtanValue.lo)) = N3.frac (-8176838708759156416147917641033533) (10995829421420319227222467543040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1978672586787 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4177695842339 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4177695842339) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2031302689730748896921 : Int) * (-4177695842339 : Int) * (10995829421420319227222467543040000 : Int) = (-8486164801420177378031672178538219 : Int) * 5000324300190331645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E2LogValue.hi) - (1 : Rat))) = N3.frac (-8486164801420177378031672178538219) (10995829421420319227222467543040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147622933871156099066888192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18442682170000000 : Int) * (419307357085 : Int) * (2147622933871156099066888192 : Int) = (60415252486416817769140625 : Int) * 1000064860038066329 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G010082Y * q11EdgeS000G010082E2AtanValue.hi) = N3.frac (60415252486416817769140625) (2147622933871156099066888192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147622933871156099066888192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8486164801420177378031672178538219 : Int) * 2147622933871156099066888192 + (60415252486416817769140625 : Int) * 10995829421420319227222467543040000) * (10995829421420319227222467543040000 : Int) = (-8176838708689723271053672178538219 : Int) * 10995829421420319227222467543040000 * 2147622933871156099066888192 := rfl
  have hBridge77 : ((q11EdgeS000G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082E2AtanValue.hi)) = N3.frac (-8176838708689723271053672178538219) (10995829421420319227222467543040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995829421420319227222467543040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-817630839309 : Int) * 10995829421420319227222467543040000 ≤ (-8176838708759156416147917641033533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4905412357225040992240361529147392 rfl
  have hInt80 : (-8176838708759156416147917641033533 : Int) * 1099511627776 < ((-817630839309 : Int)+1) * 10995829421420319227222467543040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6090417064195278234982106013892607 rfl
  have hBridge81 : (rdn ((q11EdgeS000G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082E2AtanValue.lo))) = N3.frac (-817630839309) 1099511627776 := root129_rdn_cert (-817630839309 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995829421420319227222467543040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-817630839301 : Int)-1) * 10995829421420319227222467543040000 < (-8176838708689723271053672178538219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4277156791463823800407743640109055 rfl
  have hInt84 : (-8176838708689723271053672178538219 : Int) * 1099511627776 ≤ (-817630839301 : Int) * 10995829421420319227222467543040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6718672629956495426814723902930944 rfl
  have hBridge85 : (rup ((q11EdgeS000G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082E2AtanValue.hi))) = N3.frac (-817630839301) 1099511627776 := root129_rup_cert (-817630839301 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G010082E2.g.lo = N3.frac (-817630839309) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-817630839309 : Int) * 1099511627776 = (-817630839309 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082E2AtanValue.lo))) = q11EdgeS000G010082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G010082E2.g.hi = N3.frac (-817630839301) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-817630839301 : Int) * 1099511627776 = (-817630839301 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G010082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082E2AtanValue.hi))) = q11EdgeS000G010082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G010082E2.l.lo = N3.frac (-1978672586821) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1978672586821 : Int) * 2199023255552 = (-1978672586821 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E2LogValue.lo) = q11EdgeS000G010082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G010082E2.l.hi = N3.frac (-1978672586787) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1978672586787 : Int) * 2199023255552 = (-1978672586787 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E2LogValue.hi) = q11EdgeS000G010082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G010082E2.a.lo = N3.frac (838614714169) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (838614714169 : Int) * 549755813888 = (838614714169 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G010082E2AtanValue.lo = q11EdgeS000G010082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G010082E2.a.hi = N3.frac (419307357085) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (419307357085 : Int) * 274877906944 = (419307357085 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G010082E2AtanValue.hi = q11EdgeS000G010082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G010082E2_exact : edge (q11EdgeS000G010082X - 2) q11EdgeS000G010082Y = q11EdgeS000G010082E2 := by
  rw [q11EdgeS000G010082E2U_exact]
  exact q11EdgeS000G010082E2AtU_exact

end Li2Lean.P0.Q11Data
end
