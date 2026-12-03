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
def q11EdgeS000G010082P01U : Rat := ((5078414838770018910023 : Rat) / 2500162150095165822500)
def q11EdgeS000G010082P01LogArgument : Rat := ((25792423102924664885426334364341008969860529 : Rat) / 6250810776768482474785293283772101506250000)
def q11EdgeS000G010082P01AtanArgument : Rat := ((5078414838770018910023 : Rat) / 46106705425000000000)
theorem q11EdgeS000G010082P01U_exact : q11EdgeS000G010082X - pinnedEdge 1 = q11EdgeS000G010082P01U := by
  have hBridge1 : q11EdgeS000G010082X = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500162150095165822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031951290111412186921 : Int) * 32 - (12 : Int) * 5000324300190331645000) * (2500162150095165822500 : Int) = (5078414838770018910023 : Int) * 5000324300190331645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G010082X - pinnedEdge 1) = N3.frac (5078414838770018910023) (2500162150095165822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G010082P01U = N3.frac (5078414838770018910023) (2500162150095165822500) := rfl
  have hInt9 : (2500162150095165822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500162150095165822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5078414838770018910023 : Int) * 2500162150095165822500 = (5078414838770018910023 : Int) * 2500162150095165822500 := rfl
  have hBridge12 : (q11EdgeS000G010082X - pinnedEdge 1) = q11EdgeS000G010082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G010082P01LogArgument_exact : q11EdgeS000G010082P01U ^ 2 + q11EdgeS000G010082Y ^ 2 = q11EdgeS000G010082P01LogArgument := by
  have hBridge1 : q11EdgeS000G010082P01U = N3.frac (5078414838770018910023) (2500162150095165822500) := rfl
  have hInt2 : (2500162150095165822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500162150095165822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6250810776768482474785293283772101506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5078414838770018910023 : Int) * (5078414838770018910023 : Int) * (6250810776768482474785293283772101506250000 : Int) = (25790297274639517160995709364341008969860529 : Int) * 2500162150095165822500 * 2500162150095165822500 := rfl
  have hBridge6 : (q11EdgeS000G010082P01U * q11EdgeS000G010082P01U) = N3.frac (25790297274639517160995709364341008969860529) (6250810776768482474785293283772101506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P01U ^ 2) = (q11EdgeS000G010082P01U * q11EdgeS000G010082P01U) := pow_two q11EdgeS000G010082P01U
  have hBridge8 : (q11EdgeS000G010082P01U ^ 2) = N3.frac (25790297274639517160995709364341008969860529) (6250810776768482474785293283772101506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt10 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000129724282957195965646925403536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18442682170000000 : Int) * (18442682170000000 : Int) * (1000129724282957195965646925403536241 : Int) = (340132525623635908900000000000000 : Int) * 1000064860038066329 * 1000064860038066329 := rfl
  have hBridge14 : (q11EdgeS000G010082Y * q11EdgeS000G010082Y) = N3.frac (340132525623635908900000000000000) (1000129724282957195965646925403536241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G010082Y ^ 2) = (q11EdgeS000G010082Y * q11EdgeS000G010082Y) := pow_two q11EdgeS000G010082Y
  have hBridge16 : (q11EdgeS000G010082Y ^ 2) = N3.frac (340132525623635908900000000000000) (1000129724282957195965646925403536241) := hBridge15.trans hBridge14
  have hInt17 : (6250810776768482474785293283772101506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000129724282957195965646925403536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250810776768482474785293283772101506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25790297274639517160995709364341008969860529 : Int) * 1000129724282957195965646925403536241 + (340132525623635908900000000000000 : Int) * 6250810776768482474785293283772101506250000) * (6250810776768482474785293283772101506250000 : Int) = (25792423102924664885426334364341008969860529 : Int) * 6250810776768482474785293283772101506250000 * 1000129724282957195965646925403536241 := rfl
  have hBridge21 : ((q11EdgeS000G010082P01U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = N3.frac (25792423102924664885426334364341008969860529) (6250810776768482474785293283772101506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G010082P01LogArgument = N3.frac (25792423102924664885426334364341008969860529) (6250810776768482474785293283772101506250000) := rfl
  have hInt23 : (6250810776768482474785293283772101506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6250810776768482474785293283772101506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25792423102924664885426334364341008969860529 : Int) * 6250810776768482474785293283772101506250000 = (25792423102924664885426334364341008969860529 : Int) * 6250810776768482474785293283772101506250000 := rfl
  have hBridge26 : ((q11EdgeS000G010082P01U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = q11EdgeS000G010082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G010082P01AtanArgument_exact : q11EdgeS000G010082P01U / q11EdgeS000G010082Y = q11EdgeS000G010082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G010082P01U = N3.frac (5078414838770018910023) (2500162150095165822500) := rfl
  have hBridge2 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt3 : (2500162150095165822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46106705425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18442682170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5078414838770018910023 : Int) * 1000064860038066329 * (46106705425000000000 : Int) = (5078414838770018910023 : Int) * 2500162150095165822500 * (18442682170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G010082P01U / q11EdgeS000G010082Y) = N3.frac (5078414838770018910023) (46106705425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G010082P01AtanArgument = N3.frac (5078414838770018910023) (46106705425000000000) := rfl
  have hInt10 : (46106705425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (46106705425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5078414838770018910023 : Int) * 46106705425000000000 = (5078414838770018910023 : Int) * 46106705425000000000 := rfl
  have hBridge13 : (q11EdgeS000G010082P01U / q11EdgeS000G010082Y) = q11EdgeS000G010082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G010082P01LogK : Int := 2
def q11EdgeS000G010082P01LogDown : Rat := ((567107814549 : Rat) / 549755813888)
def q11EdgeS000G010082P01LogUp : Rat := ((1134215629099 : Rat) / 1099511627776)
def q11EdgeS000G010082P01LogY : Rat := ((17352000661 : Rat) / 1116863628437)
theorem q11EdgeS000G010082P01LogK_exact : logRed q11EdgeS000G010082P01LogArgument = q11EdgeS000G010082P01LogK := by
  have hBridge1 : q11EdgeS000G010082P01LogArgument = N3.frac (25792423102924664885426334364341008969860529) (6250810776768482474785293283772101506250000) := rfl
  have hInt2 : (6250810776768482474785293283772101506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1177573916120582134517773882967910925728431 : Int) * 25792423102924664885426334364341008969860529 + (4858967222689119994257625322987065616043488 : Int) * 6250810776768482474785293283772101506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G010082P01LogArgument.num = (25792423102924664885426334364341008969860529 : Int) ∧ q11EdgeS000G010082P01LogArgument.den = (6250810776768482474785293283772101506250000 : Nat) := N3.canonical hInt2 (-1177573916120582134517773882967910925728431) (4858967222689119994257625322987065616043488) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25792423102924664885426334364341008969860529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25792423102924664885426334364341008969860529 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25792423102924664885426334364341008969860529 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6250810776768482474785293283772101506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6250810776768482474785293283772101506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6250810776768482474785293283772101506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6250810776768482474785293283772101506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25792423102924664885426334364341008969860529 : Int) * 1 * (25003243107073929899141173135088406025000000 : Int) = (25792423102924664885426334364341008969860529 : Int) * 6250810776768482474785293283772101506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G010082P01LogArgument / pow2z (2 : Int)) = N3.frac (25792423102924664885426334364341008969860529) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25003243107073929899141173135088406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25003243107073929899141173135088406024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25792423102924664885426334364341008969860529 : Int) * 3 ≤ (4 : Int) * 25003243107073929899141173135088406025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22635703119521724940285689447330597190418413 rfl
  have hBridge42 : (q11EdgeS000G010082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25003243107073929899141173135088406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25003243107073929899141173135088406024999999 rfl
  have hInt45 : (2 : Int) * 25003243107073929899141173135088406025000000 ≤ (25792423102924664885426334364341008969860529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27370783094626134857996656822846214859581587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G010082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G010082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G010082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25792423102924664885426334364341008969860529 : Int) - (Nat.log2 6250810776768482474785293283772101506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G010082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G010082P01LogDown_exact : rdn (q11EdgeS000G010082P01LogArgument / pow2z q11EdgeS000G010082P01LogK) = q11EdgeS000G010082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G010082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G010082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P01LogArgument = N3.frac (25792423102924664885426334364341008969860529) (6250810776768482474785293283772101506250000) := rfl
  have hInt10 : (6250810776768482474785293283772101506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25792423102924664885426334364341008969860529 : Int) * 1 * (25003243107073929899141173135088406025000000 : Int) = (25792423102924664885426334364341008969860529 : Int) * 6250810776768482474785293283772101506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P01LogArgument / pow2z q11EdgeS000G010082P01LogK) = N3.frac (25792423102924664885426334364341008969860529) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25003243107073929899141173135088406025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134215629098 : Int) * 25003243107073929899141173135088406025000000 ≤ (25792423102924664885426334364341008969860529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3917499924860059345395644510138649032453504 rfl
  have hInt18 : (25792423102924664885426334364341008969860529 : Int) * 1099511627776 < ((1134215629098 : Int)+1) * 25003243107073929899141173135088406025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21085743182213870553745528624949756992546495 rfl
  have hBridge19 : (rdn (q11EdgeS000G010082P01LogArgument / pow2z q11EdgeS000G010082P01LogK)) = N3.frac (1134215629098) 1099511627776 := root129_rdn_cert (1134215629098 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082P01LogDown = N3.frac (567107814549) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134215629098 : Int) * 549755813888 = (567107814549 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G010082P01LogArgument / pow2z q11EdgeS000G010082P01LogK)) = q11EdgeS000G010082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082P01LogUp_exact : rup (q11EdgeS000G010082P01LogArgument / pow2z q11EdgeS000G010082P01LogK) = q11EdgeS000G010082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G010082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G010082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P01LogArgument = N3.frac (25792423102924664885426334364341008969860529) (6250810776768482474785293283772101506250000) := rfl
  have hInt10 : (6250810776768482474785293283772101506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25792423102924664885426334364341008969860529 : Int) * 1 * (25003243107073929899141173135088406025000000 : Int) = (25792423102924664885426334364341008969860529 : Int) * 6250810776768482474785293283772101506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P01LogArgument / pow2z q11EdgeS000G010082P01LogK) = N3.frac (25792423102924664885426334364341008969860529) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25003243107073929899141173135088406025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134215629099 : Int)-1) * 25003243107073929899141173135088406025000000 < (25792423102924664885426334364341008969860529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3917499924860059345395644510138649032453503 rfl
  have hInt18 : (25792423102924664885426334364341008969860529 : Int) * 1099511627776 ≤ (1134215629099 : Int) * 25003243107073929899141173135088406025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21085743182213870553745528624949756992546496 rfl
  have hBridge19 : (rup (q11EdgeS000G010082P01LogArgument / pow2z q11EdgeS000G010082P01LogK)) = N3.frac (1134215629099) 1099511627776 := root129_rup_cert (1134215629099 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082P01LogUp = N3.frac (1134215629099) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134215629099 : Int) * 1099511627776 = (1134215629099 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G010082P01LogArgument / pow2z q11EdgeS000G010082P01LogK)) = q11EdgeS000G010082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082P01LogY_exact : logCoordinate q11EdgeS000G010082P01LogDown = q11EdgeS000G010082P01LogY := by
  have hBridge1 : q11EdgeS000G010082P01LogDown = N3.frac (567107814549) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((567107814549 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (17352000661 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G010082P01LogDown - (1 : Rat)) = N3.frac (17352000661) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((567107814549 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1116863628437 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G010082P01LogDown + (1 : Rat)) = N3.frac (1116863628437) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17352000661 : Int) * 549755813888 * (1116863628437 : Int) = (17352000661 : Int) * 549755813888 * (1116863628437 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G010082P01LogDown - (1 : Rat)) / (q11EdgeS000G010082P01LogDown + (1 : Rat))) = N3.frac (17352000661) (1116863628437) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G010082P01LogDown = ((q11EdgeS000G010082P01LogDown - (1 : Rat)) / (q11EdgeS000G010082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G010082P01LogDown = N3.frac (17352000661) (1116863628437) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G010082P01LogY = N3.frac (17352000661) (1116863628437) := rfl
  have hInt23 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17352000661 : Int) * 1116863628437 = (17352000661 : Int) * 1116863628437 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G010082P01LogDown = q11EdgeS000G010082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G010082P01LogH0 : Rat := ((10465010439930918764196562587007115845134658331732733552537245882648792061145450593751426764692917382100840694661262268136332 : Rat) / 10464168375770642750870082903574271303689936015415738655482511431625001302984260046959266159209010312775722858527436908466785)
def q11EdgeS000G010082P01LogH1 : Rat := ((2796701222898111160311170526730029297247532195167799317567006086772485439956522747571034730665039107 : Rat) / 8388888520140699281546333035270076550397783724828155729376097509790684183155304848856411679704620265)
def q11EdgeS000G010082P01LogH2 : Rat := ((1345268609475751528180638900387849003559024675813519321062504904281511753312 : Rat) / 6725183318561203656355611663716996109138382863886335456225525131109861259185)
def q11EdgeS000G010082P01LogH3 : Rat := ((154069732701616301700978802938926891411886303736895 : Rat) / 1078285652733773936873221776048451840987053440807973)
def q11EdgeS000G010082P01LogH4 : Rat := ((13723937837122527245624948 : Rat) / 123491052088020658311233931)
def q11EdgeS000G010082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082P01LogP1 : Rat := ((301091926939344436921 : Rat) / 1247384364525461195062969)
def q11EdgeS000G010082P01LogP2 : Rat := ((90656348468047528262226770866430547960241 : Rat) / 1555967752862588653496712519550435556979875094961)
def q11EdgeS000G010082P01LogP3 : Rat := ((27295894649529116349045357884681502143723624489032067240457961 : Rat) / 1940889846626610001834231360380085457182794477312073724740411293249599209)
def q11EdgeS000G010082P01LogP4 : Rat := ((8218573517560063424429019501546746375101948191723953461086066141823479685716778081 : Rat) / 2421035647948253760908032622011566104010904393889799633297575038900630355888976868356828767591521)
def q11EdgeS000G010082P01LogP5 : Rat := ((2474546137094825630289789015229594204725520589678119786057820922576920535704478856479382958779259928601 : Rat) / 3019962013209420707321813247784782483027398561447543623515876315043290419331676781229225442773163149430223047194065485849)
def q11EdgeS000G010082P01LogP6 : Rat := ((745065864718192241442491165196362635865979557472059742112642564010254668110483462645140361847801938617124446690805008277521 : Rat) / 3767053396738265696316842139551644557736642513892163156194866283386011296589352022963219454379579236741469257437863242491712627197234239133425681)
theorem q11EdgeS000G010082P01LogH6_exact : hsum (q11EdgeS000G010082P01LogY ^ 2) 6 0 = q11EdgeS000G010082P01LogH6 := by
  have hBridge1 : q11EdgeS000G010082P01LogY = N3.frac (17352000661) (1116863628437) := rfl
  have hInt2 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17352000661 : Int) * (17352000661 : Int) * (1247384364525461195062969 : Int) = (301091926939344436921 : Int) * 1116863628437 * 1116863628437 := rfl
  have hBridge6 : (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) = N3.frac (301091926939344436921) (1247384364525461195062969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P01LogY ^ 2) = (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) := pow_two q11EdgeS000G010082P01LogY
  have hBridge8 : (q11EdgeS000G010082P01LogY ^ 2) = N3.frac (301091926939344436921) (1247384364525461195062969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G010082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G010082P01LogH5_exact : hsum (q11EdgeS000G010082P01LogY ^ 2) 5 1 = q11EdgeS000G010082P01LogH5 := by
  have hBridge1 : q11EdgeS000G010082P01LogY = N3.frac (17352000661) (1116863628437) := rfl
  have hInt2 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17352000661 : Int) * (17352000661 : Int) * (1247384364525461195062969 : Int) = (301091926939344436921 : Int) * 1116863628437 * 1116863628437 := rfl
  have hBridge6 : (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) = N3.frac (301091926939344436921) (1247384364525461195062969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P01LogY ^ 2) = (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) := pow_two q11EdgeS000G010082P01LogY
  have hBridge8 : (q11EdgeS000G010082P01LogY ^ 2) = N3.frac (301091926939344436921) (1247384364525461195062969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301091926939344436921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1247384364525461195062969 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G010082P01LogY ^ 2) * q11EdgeS000G010082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082P01LogY ^ 2) * q11EdgeS000G010082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082P01LogY ^ 2) * q11EdgeS000G010082P01LogH6)) = q11EdgeS000G010082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P01LogY ^ 2) 5 0 q11EdgeS000G010082P01LogH6 q11EdgeS000G010082P01LogH5 q11EdgeS000G010082P01LogH6_exact hBridge32
theorem q11EdgeS000G010082P01LogH4_exact : hsum (q11EdgeS000G010082P01LogY ^ 2) 4 2 = q11EdgeS000G010082P01LogH4 := by
  have hBridge1 : q11EdgeS000G010082P01LogY = N3.frac (17352000661) (1116863628437) := rfl
  have hInt2 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17352000661 : Int) * (17352000661 : Int) * (1247384364525461195062969 : Int) = (301091926939344436921 : Int) * 1116863628437 * 1116863628437 := rfl
  have hBridge6 : (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) = N3.frac (301091926939344436921) (1247384364525461195062969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P01LogY ^ 2) = (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) := pow_two q11EdgeS000G010082P01LogY
  have hBridge8 : (q11EdgeS000G010082P01LogY ^ 2) = N3.frac (301091926939344436921) (1247384364525461195062969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P01LogH4 = N3.frac (13723937837122527245624948) (123491052088020658311233931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13721228009780073145692659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301091926939344436921 : Int) * (1 : Int) * (13721228009780073145692659 : Int) = (301091926939344436921 : Int) * 1247384364525461195062969 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G010082P01LogY ^ 2) * q11EdgeS000G010082P01LogH5) = N3.frac (301091926939344436921) (13721228009780073145692659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13721228009780073145692659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123491052088020658311233931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13721228009780073145692659 + (301091926939344436921 : Int) * 9) * (123491052088020658311233931 : Int) = (13723937837122527245624948 : Int) * 9 * 13721228009780073145692659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082P01LogY ^ 2) * q11EdgeS000G010082P01LogH5)) = N3.frac (13723937837122527245624948) (123491052088020658311233931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123491052088020658311233931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123491052088020658311233931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13723937837122527245624948 : Int) * 123491052088020658311233931 = (13723937837122527245624948 : Int) * 123491052088020658311233931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082P01LogY ^ 2) * q11EdgeS000G010082P01LogH5)) = q11EdgeS000G010082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P01LogY ^ 2) 4 1 q11EdgeS000G010082P01LogH5 q11EdgeS000G010082P01LogH4 q11EdgeS000G010082P01LogH5_exact hBridge32
theorem q11EdgeS000G010082P01LogH3_exact : hsum (q11EdgeS000G010082P01LogY ^ 2) 3 3 = q11EdgeS000G010082P01LogH3 := by
  have hBridge1 : q11EdgeS000G010082P01LogY = N3.frac (17352000661) (1116863628437) := rfl
  have hInt2 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17352000661 : Int) * (17352000661 : Int) * (1247384364525461195062969 : Int) = (301091926939344436921 : Int) * 1116863628437 * 1116863628437 := rfl
  have hBridge6 : (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) = N3.frac (301091926939344436921) (1247384364525461195062969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P01LogY ^ 2) = (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) := pow_two q11EdgeS000G010082P01LogY
  have hBridge8 : (q11EdgeS000G010082P01LogY ^ 2) = N3.frac (301091926939344436921) (1247384364525461195062969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P01LogH3 = N3.frac (154069732701616301700978802938926891411886303736895) (1078285652733773936873221776048451840987053440807973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P01LogH4 = N3.frac (13723937837122527245624948) (123491052088020658311233931) := rfl
  have hInt19 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123491052088020658311233931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (154040807533396276696174539435493120141007634401139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301091926939344436921 : Int) * (13723937837122527245624948 : Int) * (154040807533396276696174539435493120141007634401139 : Int) = (4132166888575000686323357633395895839809905108 : Int) * 1247384364525461195062969 * 123491052088020658311233931 := rfl
  have hBridge23 : ((q11EdgeS000G010082P01LogY ^ 2) * q11EdgeS000G010082P01LogH4) = N3.frac (4132166888575000686323357633395895839809905108) (154040807533396276696174539435493120141007634401139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (154040807533396276696174539435493120141007634401139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1078285652733773936873221776048451840987053440807973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 154040807533396276696174539435493120141007634401139 + (4132166888575000686323357633395895839809905108 : Int) * 7) * (1078285652733773936873221776048451840987053440807973 : Int) = (154069732701616301700978802938926891411886303736895 : Int) * 7 * 154040807533396276696174539435493120141007634401139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082P01LogY ^ 2) * q11EdgeS000G010082P01LogH4)) = N3.frac (154069732701616301700978802938926891411886303736895) (1078285652733773936873221776048451840987053440807973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1078285652733773936873221776048451840987053440807973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1078285652733773936873221776048451840987053440807973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154069732701616301700978802938926891411886303736895 : Int) * 1078285652733773936873221776048451840987053440807973 = (154069732701616301700978802938926891411886303736895 : Int) * 1078285652733773936873221776048451840987053440807973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082P01LogY ^ 2) * q11EdgeS000G010082P01LogH4)) = q11EdgeS000G010082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P01LogY ^ 2) 3 2 q11EdgeS000G010082P01LogH4 q11EdgeS000G010082P01LogH3 q11EdgeS000G010082P01LogH4_exact hBridge32
theorem q11EdgeS000G010082P01LogH2_exact : hsum (q11EdgeS000G010082P01LogY ^ 2) 2 4 = q11EdgeS000G010082P01LogH2 := by
  have hBridge1 : q11EdgeS000G010082P01LogY = N3.frac (17352000661) (1116863628437) := rfl
  have hInt2 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17352000661 : Int) * (17352000661 : Int) * (1247384364525461195062969 : Int) = (301091926939344436921 : Int) * 1116863628437 * 1116863628437 := rfl
  have hBridge6 : (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) = N3.frac (301091926939344436921) (1247384364525461195062969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P01LogY ^ 2) = (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) := pow_two q11EdgeS000G010082P01LogY
  have hBridge8 : (q11EdgeS000G010082P01LogY ^ 2) = N3.frac (301091926939344436921) (1247384364525461195062969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P01LogH2 = N3.frac (1345268609475751528180638900387849003559024675813519321062504904281511753312) (6725183318561203656355611663716996109138382863886335456225525131109861259185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P01LogH3 = N3.frac (154069732701616301700978802938926891411886303736895) (1078285652733773936873221776048451840987053440807973) := rfl
  have hInt19 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1078285652733773936873221776048451840987053440807973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1345036663712240731271122332743399221827676572777267091245105026221972251837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301091926939344436921 : Int) * (154069732701616301700978802938926891411886303736895 : Int) * (1345036663712240731271122332743399221827676572777267091245105026221972251837 : Int) = (46389152702159381903313528889956346269620607250445963479975611907900295 : Int) * 1247384364525461195062969 * 1078285652733773936873221776048451840987053440807973 := rfl
  have hBridge23 : ((q11EdgeS000G010082P01LogY ^ 2) * q11EdgeS000G010082P01LogH3) = N3.frac (46389152702159381903313528889956346269620607250445963479975611907900295) (1345036663712240731271122332743399221827676572777267091245105026221972251837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1345036663712240731271122332743399221827676572777267091245105026221972251837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6725183318561203656355611663716996109138382863886335456225525131109861259185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1345036663712240731271122332743399221827676572777267091245105026221972251837 + (46389152702159381903313528889956346269620607250445963479975611907900295 : Int) * 5) * (6725183318561203656355611663716996109138382863886335456225525131109861259185 : Int) = (1345268609475751528180638900387849003559024675813519321062504904281511753312 : Int) * 5 * 1345036663712240731271122332743399221827676572777267091245105026221972251837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082P01LogY ^ 2) * q11EdgeS000G010082P01LogH3)) = N3.frac (1345268609475751528180638900387849003559024675813519321062504904281511753312) (6725183318561203656355611663716996109138382863886335456225525131109861259185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6725183318561203656355611663716996109138382863886335456225525131109861259185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6725183318561203656355611663716996109138382863886335456225525131109861259185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1345268609475751528180638900387849003559024675813519321062504904281511753312 : Int) * 6725183318561203656355611663716996109138382863886335456225525131109861259185 = (1345268609475751528180638900387849003559024675813519321062504904281511753312 : Int) * 6725183318561203656355611663716996109138382863886335456225525131109861259185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082P01LogY ^ 2) * q11EdgeS000G010082P01LogH3)) = q11EdgeS000G010082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P01LogY ^ 2) 2 3 q11EdgeS000G010082P01LogH3 q11EdgeS000G010082P01LogH2 q11EdgeS000G010082P01LogH3_exact hBridge32
theorem q11EdgeS000G010082P01LogH1_exact : hsum (q11EdgeS000G010082P01LogY ^ 2) 1 5 = q11EdgeS000G010082P01LogH1 := by
  have hBridge1 : q11EdgeS000G010082P01LogY = N3.frac (17352000661) (1116863628437) := rfl
  have hInt2 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17352000661 : Int) * (17352000661 : Int) * (1247384364525461195062969 : Int) = (301091926939344436921 : Int) * 1116863628437 * 1116863628437 := rfl
  have hBridge6 : (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) = N3.frac (301091926939344436921) (1247384364525461195062969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P01LogY ^ 2) = (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) := pow_two q11EdgeS000G010082P01LogY
  have hBridge8 : (q11EdgeS000G010082P01LogY ^ 2) = N3.frac (301091926939344436921) (1247384364525461195062969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P01LogH1 = N3.frac (2796701222898111160311170526730029297247532195167799317567006086772485439956522747571034730665039107) (8388888520140699281546333035270076550397783724828155729376097509790684183155304848856411679704620265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P01LogH2 = N3.frac (1345268609475751528180638900387849003559024675813519321062504904281511753312) (6725183318561203656355611663716996109138382863886335456225525131109861259185) := rfl
  have hInt19 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6725183318561203656355611663716996109138382863886335456225525131109861259185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8388888520140699281546333035270076550397783724828155729376097509790684183155304848856411679704620265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301091926939344436921 : Int) * (1345268609475751528180638900387849003559024675813519321062504904281511753312 : Int) * (8388888520140699281546333035270076550397783724828155729376097509790684183155304848856411679704620265 : Int) = (405049517878066462392848306670447114937620225080741108306916842257378904754464618897504096832352 : Int) * 1247384364525461195062969 * 6725183318561203656355611663716996109138382863886335456225525131109861259185 := rfl
  have hBridge23 : ((q11EdgeS000G010082P01LogY ^ 2) * q11EdgeS000G010082P01LogH2) = N3.frac (405049517878066462392848306670447114937620225080741108306916842257378904754464618897504096832352) (8388888520140699281546333035270076550397783724828155729376097509790684183155304848856411679704620265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8388888520140699281546333035270076550397783724828155729376097509790684183155304848856411679704620265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8388888520140699281546333035270076550397783724828155729376097509790684183155304848856411679704620265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8388888520140699281546333035270076550397783724828155729376097509790684183155304848856411679704620265 + (405049517878066462392848306670447114937620225080741108306916842257378904754464618897504096832352 : Int) * 3) * (8388888520140699281546333035270076550397783724828155729376097509790684183155304848856411679704620265 : Int) = (2796701222898111160311170526730029297247532195167799317567006086772485439956522747571034730665039107 : Int) * 3 * 8388888520140699281546333035270076550397783724828155729376097509790684183155304848856411679704620265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082P01LogY ^ 2) * q11EdgeS000G010082P01LogH2)) = N3.frac (2796701222898111160311170526730029297247532195167799317567006086772485439956522747571034730665039107) (8388888520140699281546333035270076550397783724828155729376097509790684183155304848856411679704620265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8388888520140699281546333035270076550397783724828155729376097509790684183155304848856411679704620265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8388888520140699281546333035270076550397783724828155729376097509790684183155304848856411679704620265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2796701222898111160311170526730029297247532195167799317567006086772485439956522747571034730665039107 : Int) * 8388888520140699281546333035270076550397783724828155729376097509790684183155304848856411679704620265 = (2796701222898111160311170526730029297247532195167799317567006086772485439956522747571034730665039107 : Int) * 8388888520140699281546333035270076550397783724828155729376097509790684183155304848856411679704620265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082P01LogY ^ 2) * q11EdgeS000G010082P01LogH2)) = q11EdgeS000G010082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P01LogY ^ 2) 1 4 q11EdgeS000G010082P01LogH2 q11EdgeS000G010082P01LogH1 q11EdgeS000G010082P01LogH2_exact hBridge32
theorem q11EdgeS000G010082P01LogH0_exact : hsum (q11EdgeS000G010082P01LogY ^ 2) 0 6 = q11EdgeS000G010082P01LogH0 := by
  have hBridge1 : q11EdgeS000G010082P01LogY = N3.frac (17352000661) (1116863628437) := rfl
  have hInt2 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17352000661 : Int) * (17352000661 : Int) * (1247384364525461195062969 : Int) = (301091926939344436921 : Int) * 1116863628437 * 1116863628437 := rfl
  have hBridge6 : (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) = N3.frac (301091926939344436921) (1247384364525461195062969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P01LogY ^ 2) = (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) := pow_two q11EdgeS000G010082P01LogY
  have hBridge8 : (q11EdgeS000G010082P01LogY ^ 2) = N3.frac (301091926939344436921) (1247384364525461195062969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P01LogH0 = N3.frac (10465010439930918764196562587007115845134658331732733552537245882648792061145450593751426764692917382100840694661262268136332) (10464168375770642750870082903574271303689936015415738655482511431625001302984260046959266159209010312775722858527436908466785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P01LogH1 = N3.frac (2796701222898111160311170526730029297247532195167799317567006086772485439956522747571034730665039107) (8388888520140699281546333035270076550397783724828155729376097509790684183155304848856411679704620265) := rfl
  have hInt19 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8388888520140699281546333035270076550397783724828155729376097509790684183155304848856411679704620265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10464168375770642750870082903574271303689936015415738655482511431625001302984260046959266159209010312775722858527436908466785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301091926939344436921 : Int) * (2796701222898111160311170526730029297247532195167799317567006086772485439956522747571034730665039107 : Int) * (10464168375770642750870082903574271303689936015415738655482511431625001302984260046959266159209010312775722858527436908466785 : Int) = (842064160276013326479683432844541444722316316994897054734451023790758161190546792160605483907069325117836133825359669547 : Int) * 1247384364525461195062969 * 8388888520140699281546333035270076550397783724828155729376097509790684183155304848856411679704620265 := rfl
  have hBridge23 : ((q11EdgeS000G010082P01LogY ^ 2) * q11EdgeS000G010082P01LogH1) = N3.frac (842064160276013326479683432844541444722316316994897054734451023790758161190546792160605483907069325117836133825359669547) (10464168375770642750870082903574271303689936015415738655482511431625001302984260046959266159209010312775722858527436908466785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10464168375770642750870082903574271303689936015415738655482511431625001302984260046959266159209010312775722858527436908466785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10464168375770642750870082903574271303689936015415738655482511431625001302984260046959266159209010312775722858527436908466785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10464168375770642750870082903574271303689936015415738655482511431625001302984260046959266159209010312775722858527436908466785 + (842064160276013326479683432844541444722316316994897054734451023790758161190546792160605483907069325117836133825359669547 : Int) * 1) * (10464168375770642750870082903574271303689936015415738655482511431625001302984260046959266159209010312775722858527436908466785 : Int) = (10465010439930918764196562587007115845134658331732733552537245882648792061145450593751426764692917382100840694661262268136332 : Int) * 1 * 10464168375770642750870082903574271303689936015415738655482511431625001302984260046959266159209010312775722858527436908466785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082P01LogY ^ 2) * q11EdgeS000G010082P01LogH1)) = N3.frac (10465010439930918764196562587007115845134658331732733552537245882648792061145450593751426764692917382100840694661262268136332) (10464168375770642750870082903574271303689936015415738655482511431625001302984260046959266159209010312775722858527436908466785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10464168375770642750870082903574271303689936015415738655482511431625001302984260046959266159209010312775722858527436908466785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10464168375770642750870082903574271303689936015415738655482511431625001302984260046959266159209010312775722858527436908466785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10465010439930918764196562587007115845134658331732733552537245882648792061145450593751426764692917382100840694661262268136332 : Int) * 10464168375770642750870082903574271303689936015415738655482511431625001302984260046959266159209010312775722858527436908466785 = (10465010439930918764196562587007115845134658331732733552537245882648792061145450593751426764692917382100840694661262268136332 : Int) * 10464168375770642750870082903574271303689936015415738655482511431625001302984260046959266159209010312775722858527436908466785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082P01LogY ^ 2) * q11EdgeS000G010082P01LogH1)) = q11EdgeS000G010082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P01LogY ^ 2) 0 5 q11EdgeS000G010082P01LogH1 q11EdgeS000G010082P01LogH0 q11EdgeS000G010082P01LogH1_exact hBridge32
theorem q11EdgeS000G010082P01LogP0_exact : (q11EdgeS000G010082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G010082P01LogP0 := by
  have hBridge1 : q11EdgeS000G010082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G010082P01LogP1_exact : (q11EdgeS000G010082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G010082P01LogP1 := by
  have hBridge1 : q11EdgeS000G010082P01LogP1 = N3.frac (301091926939344436921) (1247384364525461195062969) := rfl
  have hBridge2 : q11EdgeS000G010082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082P01LogY = N3.frac (17352000661) (1116863628437) := rfl
  have hInt4 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17352000661 : Int) * (17352000661 : Int) * (1247384364525461195062969 : Int) = (301091926939344436921 : Int) * 1116863628437 * 1116863628437 := rfl
  have hBridge8 : (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) = N3.frac (301091926939344436921) (1247384364525461195062969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P01LogY ^ 2) = (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) := pow_two q11EdgeS000G010082P01LogY
  have hBridge10 : (q11EdgeS000G010082P01LogY ^ 2) = N3.frac (301091926939344436921) (1247384364525461195062969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (301091926939344436921 : Int) * (1247384364525461195062969 : Int) = (301091926939344436921 : Int) * 1 * 1247384364525461195062969 := rfl
  have hBridge15 : (q11EdgeS000G010082P01LogP0 * (q11EdgeS000G010082P01LogY ^ 2)) = N3.frac (301091926939344436921) (1247384364525461195062969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (301091926939344436921 : Int) * 1247384364525461195062969 = (301091926939344436921 : Int) * 1247384364525461195062969 := rfl
  have hBridge19 : (q11EdgeS000G010082P01LogP0 * (q11EdgeS000G010082P01LogY ^ 2)) = q11EdgeS000G010082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P01LogY ^ 2) 0 q11EdgeS000G010082P01LogP0 q11EdgeS000G010082P01LogP1 q11EdgeS000G010082P01LogP0_exact hBridge19
theorem q11EdgeS000G010082P01LogP2_exact : (q11EdgeS000G010082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G010082P01LogP2 := by
  have hBridge1 : q11EdgeS000G010082P01LogP2 = N3.frac (90656348468047528262226770866430547960241) (1555967752862588653496712519550435556979875094961) := rfl
  have hBridge2 : q11EdgeS000G010082P01LogP1 = N3.frac (301091926939344436921) (1247384364525461195062969) := rfl
  have hBridge3 : q11EdgeS000G010082P01LogY = N3.frac (17352000661) (1116863628437) := rfl
  have hInt4 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17352000661 : Int) * (17352000661 : Int) * (1247384364525461195062969 : Int) = (301091926939344436921 : Int) * 1116863628437 * 1116863628437 := rfl
  have hBridge8 : (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) = N3.frac (301091926939344436921) (1247384364525461195062969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P01LogY ^ 2) = (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) := pow_two q11EdgeS000G010082P01LogY
  have hBridge10 : (q11EdgeS000G010082P01LogY ^ 2) = N3.frac (301091926939344436921) (1247384364525461195062969) := hBridge9.trans hBridge8
  have hInt11 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1555967752862588653496712519550435556979875094961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (301091926939344436921 : Int) * (301091926939344436921 : Int) * (1555967752862588653496712519550435556979875094961 : Int) = (90656348468047528262226770866430547960241 : Int) * 1247384364525461195062969 * 1247384364525461195062969 := rfl
  have hBridge15 : (q11EdgeS000G010082P01LogP1 * (q11EdgeS000G010082P01LogY ^ 2)) = N3.frac (90656348468047528262226770866430547960241) (1555967752862588653496712519550435556979875094961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1555967752862588653496712519550435556979875094961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1555967752862588653496712519550435556979875094961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90656348468047528262226770866430547960241 : Int) * 1555967752862588653496712519550435556979875094961 = (90656348468047528262226770866430547960241 : Int) * 1555967752862588653496712519550435556979875094961 := rfl
  have hBridge19 : (q11EdgeS000G010082P01LogP1 * (q11EdgeS000G010082P01LogY ^ 2)) = q11EdgeS000G010082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P01LogY ^ 2) 1 q11EdgeS000G010082P01LogP1 q11EdgeS000G010082P01LogP2 q11EdgeS000G010082P01LogP1_exact hBridge19
theorem q11EdgeS000G010082P01LogP3_exact : (q11EdgeS000G010082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G010082P01LogP3 := by
  have hBridge1 : q11EdgeS000G010082P01LogP3 = N3.frac (27295894649529116349045357884681502143723624489032067240457961) (1940889846626610001834231360380085457182794477312073724740411293249599209) := rfl
  have hBridge2 : q11EdgeS000G010082P01LogP2 = N3.frac (90656348468047528262226770866430547960241) (1555967752862588653496712519550435556979875094961) := rfl
  have hBridge3 : q11EdgeS000G010082P01LogY = N3.frac (17352000661) (1116863628437) := rfl
  have hInt4 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17352000661 : Int) * (17352000661 : Int) * (1247384364525461195062969 : Int) = (301091926939344436921 : Int) * 1116863628437 * 1116863628437 := rfl
  have hBridge8 : (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) = N3.frac (301091926939344436921) (1247384364525461195062969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P01LogY ^ 2) = (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) := pow_two q11EdgeS000G010082P01LogY
  have hBridge10 : (q11EdgeS000G010082P01LogY ^ 2) = N3.frac (301091926939344436921) (1247384364525461195062969) := hBridge9.trans hBridge8
  have hInt11 : (1555967752862588653496712519550435556979875094961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1940889846626610001834231360380085457182794477312073724740411293249599209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90656348468047528262226770866430547960241 : Int) * (301091926939344436921 : Int) * (1940889846626610001834231360380085457182794477312073724740411293249599209 : Int) = (27295894649529116349045357884681502143723624489032067240457961 : Int) * 1555967752862588653496712519550435556979875094961 * 1247384364525461195062969 := rfl
  have hBridge15 : (q11EdgeS000G010082P01LogP2 * (q11EdgeS000G010082P01LogY ^ 2)) = N3.frac (27295894649529116349045357884681502143723624489032067240457961) (1940889846626610001834231360380085457182794477312073724740411293249599209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1940889846626610001834231360380085457182794477312073724740411293249599209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1940889846626610001834231360380085457182794477312073724740411293249599209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27295894649529116349045357884681502143723624489032067240457961 : Int) * 1940889846626610001834231360380085457182794477312073724740411293249599209 = (27295894649529116349045357884681502143723624489032067240457961 : Int) * 1940889846626610001834231360380085457182794477312073724740411293249599209 := rfl
  have hBridge19 : (q11EdgeS000G010082P01LogP2 * (q11EdgeS000G010082P01LogY ^ 2)) = q11EdgeS000G010082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P01LogY ^ 2) 2 q11EdgeS000G010082P01LogP2 q11EdgeS000G010082P01LogP3 q11EdgeS000G010082P01LogP2_exact hBridge19
theorem q11EdgeS000G010082P01LogP4_exact : (q11EdgeS000G010082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G010082P01LogP4 := by
  have hBridge1 : q11EdgeS000G010082P01LogP4 = N3.frac (8218573517560063424429019501546746375101948191723953461086066141823479685716778081) (2421035647948253760908032622011566104010904393889799633297575038900630355888976868356828767591521) := rfl
  have hBridge2 : q11EdgeS000G010082P01LogP3 = N3.frac (27295894649529116349045357884681502143723624489032067240457961) (1940889846626610001834231360380085457182794477312073724740411293249599209) := rfl
  have hBridge3 : q11EdgeS000G010082P01LogY = N3.frac (17352000661) (1116863628437) := rfl
  have hInt4 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17352000661 : Int) * (17352000661 : Int) * (1247384364525461195062969 : Int) = (301091926939344436921 : Int) * 1116863628437 * 1116863628437 := rfl
  have hBridge8 : (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) = N3.frac (301091926939344436921) (1247384364525461195062969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P01LogY ^ 2) = (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) := pow_two q11EdgeS000G010082P01LogY
  have hBridge10 : (q11EdgeS000G010082P01LogY ^ 2) = N3.frac (301091926939344436921) (1247384364525461195062969) := hBridge9.trans hBridge8
  have hInt11 : (1940889846626610001834231360380085457182794477312073724740411293249599209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2421035647948253760908032622011566104010904393889799633297575038900630355888976868356828767591521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27295894649529116349045357884681502143723624489032067240457961 : Int) * (301091926939344436921 : Int) * (2421035647948253760908032622011566104010904393889799633297575038900630355888976868356828767591521 : Int) = (8218573517560063424429019501546746375101948191723953461086066141823479685716778081 : Int) * 1940889846626610001834231360380085457182794477312073724740411293249599209 * 1247384364525461195062969 := rfl
  have hBridge15 : (q11EdgeS000G010082P01LogP3 * (q11EdgeS000G010082P01LogY ^ 2)) = N3.frac (8218573517560063424429019501546746375101948191723953461086066141823479685716778081) (2421035647948253760908032622011566104010904393889799633297575038900630355888976868356828767591521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2421035647948253760908032622011566104010904393889799633297575038900630355888976868356828767591521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2421035647948253760908032622011566104010904393889799633297575038900630355888976868356828767591521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8218573517560063424429019501546746375101948191723953461086066141823479685716778081 : Int) * 2421035647948253760908032622011566104010904393889799633297575038900630355888976868356828767591521 = (8218573517560063424429019501546746375101948191723953461086066141823479685716778081 : Int) * 2421035647948253760908032622011566104010904393889799633297575038900630355888976868356828767591521 := rfl
  have hBridge19 : (q11EdgeS000G010082P01LogP3 * (q11EdgeS000G010082P01LogY ^ 2)) = q11EdgeS000G010082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P01LogY ^ 2) 3 q11EdgeS000G010082P01LogP3 q11EdgeS000G010082P01LogP4 q11EdgeS000G010082P01LogP3_exact hBridge19
theorem q11EdgeS000G010082P01LogP5_exact : (q11EdgeS000G010082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G010082P01LogP5 := by
  have hBridge1 : q11EdgeS000G010082P01LogP5 = N3.frac (2474546137094825630289789015229594204725520589678119786057820922576920535704478856479382958779259928601) (3019962013209420707321813247784782483027398561447543623515876315043290419331676781229225442773163149430223047194065485849) := rfl
  have hBridge2 : q11EdgeS000G010082P01LogP4 = N3.frac (8218573517560063424429019501546746375101948191723953461086066141823479685716778081) (2421035647948253760908032622011566104010904393889799633297575038900630355888976868356828767591521) := rfl
  have hBridge3 : q11EdgeS000G010082P01LogY = N3.frac (17352000661) (1116863628437) := rfl
  have hInt4 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17352000661 : Int) * (17352000661 : Int) * (1247384364525461195062969 : Int) = (301091926939344436921 : Int) * 1116863628437 * 1116863628437 := rfl
  have hBridge8 : (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) = N3.frac (301091926939344436921) (1247384364525461195062969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P01LogY ^ 2) = (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) := pow_two q11EdgeS000G010082P01LogY
  have hBridge10 : (q11EdgeS000G010082P01LogY ^ 2) = N3.frac (301091926939344436921) (1247384364525461195062969) := hBridge9.trans hBridge8
  have hInt11 : (2421035647948253760908032622011566104010904393889799633297575038900630355888976868356828767591521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3019962013209420707321813247784782483027398561447543623515876315043290419331676781229225442773163149430223047194065485849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8218573517560063424429019501546746375101948191723953461086066141823479685716778081 : Int) * (301091926939344436921 : Int) * (3019962013209420707321813247784782483027398561447543623515876315043290419331676781229225442773163149430223047194065485849 : Int) = (2474546137094825630289789015229594204725520589678119786057820922576920535704478856479382958779259928601 : Int) * 2421035647948253760908032622011566104010904393889799633297575038900630355888976868356828767591521 * 1247384364525461195062969 := rfl
  have hBridge15 : (q11EdgeS000G010082P01LogP4 * (q11EdgeS000G010082P01LogY ^ 2)) = N3.frac (2474546137094825630289789015229594204725520589678119786057820922576920535704478856479382958779259928601) (3019962013209420707321813247784782483027398561447543623515876315043290419331676781229225442773163149430223047194065485849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3019962013209420707321813247784782483027398561447543623515876315043290419331676781229225442773163149430223047194065485849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3019962013209420707321813247784782483027398561447543623515876315043290419331676781229225442773163149430223047194065485849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2474546137094825630289789015229594204725520589678119786057820922576920535704478856479382958779259928601 : Int) * 3019962013209420707321813247784782483027398561447543623515876315043290419331676781229225442773163149430223047194065485849 = (2474546137094825630289789015229594204725520589678119786057820922576920535704478856479382958779259928601 : Int) * 3019962013209420707321813247784782483027398561447543623515876315043290419331676781229225442773163149430223047194065485849 := rfl
  have hBridge19 : (q11EdgeS000G010082P01LogP4 * (q11EdgeS000G010082P01LogY ^ 2)) = q11EdgeS000G010082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P01LogY ^ 2) 4 q11EdgeS000G010082P01LogP4 q11EdgeS000G010082P01LogP5 q11EdgeS000G010082P01LogP4_exact hBridge19
theorem q11EdgeS000G010082P01LogP6_exact : (q11EdgeS000G010082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G010082P01LogP6 := by
  have hBridge1 : q11EdgeS000G010082P01LogP6 = N3.frac (745065864718192241442491165196362635865979557472059742112642564010254668110483462645140361847801938617124446690805008277521) (3767053396738265696316842139551644557736642513892163156194866283386011296589352022963219454379579236741469257437863242491712627197234239133425681) := rfl
  have hBridge2 : q11EdgeS000G010082P01LogP5 = N3.frac (2474546137094825630289789015229594204725520589678119786057820922576920535704478856479382958779259928601) (3019962013209420707321813247784782483027398561447543623515876315043290419331676781229225442773163149430223047194065485849) := rfl
  have hBridge3 : q11EdgeS000G010082P01LogY = N3.frac (17352000661) (1116863628437) := rfl
  have hInt4 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17352000661 : Int) * (17352000661 : Int) * (1247384364525461195062969 : Int) = (301091926939344436921 : Int) * 1116863628437 * 1116863628437 := rfl
  have hBridge8 : (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) = N3.frac (301091926939344436921) (1247384364525461195062969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P01LogY ^ 2) = (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) := pow_two q11EdgeS000G010082P01LogY
  have hBridge10 : (q11EdgeS000G010082P01LogY ^ 2) = N3.frac (301091926939344436921) (1247384364525461195062969) := hBridge9.trans hBridge8
  have hInt11 : (3019962013209420707321813247784782483027398561447543623515876315043290419331676781229225442773163149430223047194065485849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3767053396738265696316842139551644557736642513892163156194866283386011296589352022963219454379579236741469257437863242491712627197234239133425681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2474546137094825630289789015229594204725520589678119786057820922576920535704478856479382958779259928601 : Int) * (301091926939344436921 : Int) * (3767053396738265696316842139551644557736642513892163156194866283386011296589352022963219454379579236741469257437863242491712627197234239133425681 : Int) = (745065864718192241442491165196362635865979557472059742112642564010254668110483462645140361847801938617124446690805008277521 : Int) * 3019962013209420707321813247784782483027398561447543623515876315043290419331676781229225442773163149430223047194065485849 * 1247384364525461195062969 := rfl
  have hBridge15 : (q11EdgeS000G010082P01LogP5 * (q11EdgeS000G010082P01LogY ^ 2)) = N3.frac (745065864718192241442491165196362635865979557472059742112642564010254668110483462645140361847801938617124446690805008277521) (3767053396738265696316842139551644557736642513892163156194866283386011296589352022963219454379579236741469257437863242491712627197234239133425681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3767053396738265696316842139551644557736642513892163156194866283386011296589352022963219454379579236741469257437863242491712627197234239133425681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3767053396738265696316842139551644557736642513892163156194866283386011296589352022963219454379579236741469257437863242491712627197234239133425681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (745065864718192241442491165196362635865979557472059742112642564010254668110483462645140361847801938617124446690805008277521 : Int) * 3767053396738265696316842139551644557736642513892163156194866283386011296589352022963219454379579236741469257437863242491712627197234239133425681 = (745065864718192241442491165196362635865979557472059742112642564010254668110483462645140361847801938617124446690805008277521 : Int) * 3767053396738265696316842139551644557736642513892163156194866283386011296589352022963219454379579236741469257437863242491712627197234239133425681 := rfl
  have hBridge19 : (q11EdgeS000G010082P01LogP5 * (q11EdgeS000G010082P01LogY ^ 2)) = q11EdgeS000G010082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P01LogY ^ 2) 5 q11EdgeS000G010082P01LogP5 q11EdgeS000G010082P01LogP6 q11EdgeS000G010082P01LogP5_exact hBridge19
def q11EdgeS000G010082P01LogPositive : QI := ⟨((389603586539 : Rat) / 274877906944), ((779207173079 : Rat) / 549755813888)⟩
theorem q11EdgeS000G010082P01LogPositive_exact : logPos q11EdgeS000G010082P01LogArgument q11EdgeS000G010082P01LogK = q11EdgeS000G010082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G010082P01LogArgument q11EdgeS000G010082P01LogK q11EdgeS000G010082P01LogDown q11EdgeS000G010082P01LogUp q11EdgeS000G010082P01LogY q11EdgeS000G010082P01LogH0 q11EdgeS000G010082P01LogP6 q11EdgeS000G010082P01LogPositive
    q11EdgeS000G010082P01LogDown_exact q11EdgeS000G010082P01LogUp_exact q11EdgeS000G010082P01LogY_exact q11EdgeS000G010082P01LogH0_exact q11EdgeS000G010082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P01LogDown = N3.frac (567107814549) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G010082P01LogUp = N3.frac (1134215629099) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G010082P01LogY = N3.frac (17352000661) (1116863628437) := rfl
  have hBridge7 : q11EdgeS000G010082P01LogH0 = N3.frac (10465010439930918764196562587007115845134658331732733552537245882648792061145450593751426764692917382100840694661262268136332) (10464168375770642750870082903574271303689936015415738655482511431625001302984260046959266159209010312775722858527436908466785) := rfl
  have hBridge8 : q11EdgeS000G010082P01LogP6 = N3.frac (745065864718192241442491165196362635865979557472059742112642564010254668110483462645140361847801938617124446690805008277521) (3767053396738265696316842139551644557736642513892163156194866283386011296589352022963219454379579236741469257437863242491712627197234239133425681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (567107814549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567107814548 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G010082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1116863628437 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116863628436 rfl
  have hInt15 : (0 : Int) * 1116863628437 ≤ (17352000661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17352000661 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G010082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10464168375770642750870082903574271303689936015415738655482511431625001302984260046959266159209010312775722858527436908466785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11687049060738908938840431830476961044557388284977587841798717600522030386375853472346498011313000179790446088780474812307807341595965045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17352000661 : Int) * (10465010439930918764196562587007115845134658331732733552537245882648792061145450593751426764692917382100840694661262268136332 : Int) * (11687049060738908938840431830476961044557388284977587841798717600522030386375853472346498011313000179790446088780474812307807341595965045 : Int) = (181588868071053203190676057143675344156480165006235549878963168782841368275847411119917599690644593876232177302417922047795992102115452 : Int) * 1116863628437 * 10464168375770642750870082903574271303689936015415738655482511431625001302984260046959266159209010312775722858527436908466785 := rfl
  have hBridge21 : (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogH0) = N3.frac (181588868071053203190676057143675344156480165006235549878963168782841368275847411119917599690644593876232177302417922047795992102115452) (11687049060738908938840431830476961044557388284977587841798717600522030386375853472346498011313000179790446088780474812307807341595965045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (11687049060738908938840431830476961044557388284977587841798717600522030386375853472346498011313000179790446088780474812307807341595965045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11687049060738908938840431830476961044557388284977587841798717600522030386375853472346498011313000179790446088780474812307807341595965045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (181588868071053203190676057143675344156480165006235549878963168782841368275847411119917599690644593876232177302417922047795992102115452 : Int) * (11687049060738908938840431830476961044557388284977587841798717600522030386375853472346498011313000179790446088780474812307807341595965045 : Int) = (363177736142106406381352114287350688312960330012471099757926337565682736551694822239835199381289187752464354604835844095591984204230904 : Int) * 1 * 11687049060738908938840431830476961044557388284977587841798717600522030386375853472346498011313000179790446088780474812307807341595965045 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogH0)) = N3.frac (363177736142106406381352114287350688312960330012471099757926337565682736551694822239835199381289187752464354604835844095591984204230904) (11687049060738908938840431830476961044557388284977587841798717600522030386375853472346498011313000179790446088780474812307807341595965045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3767053396738265696316842139551644557736642513892163156194866283386011296589352022963219454379579236741469257437863242491712627197234239133425681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4207284925197025126390996658773392049104270698335554521966604331494533266997454663145387424413484257024424379368539991077484161713792921969568744651337690597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17352000661 : Int) * (745065864718192241442491165196362635865979557472059742112642564010254668110483462645140361847801938617124446690805008277521 : Int) * (4207284925197025126390996658773392049104270698335554521966604331494533266997454663145387424413484257024424379368539991077484161713792921969568744651337690597 : Int) = (12928383377078608352235178291973944652342179588667668134170063307162673811831444664848044367220838420281424824898107766253654863441381 : Int) * 1116863628437 * 3767053396738265696316842139551644557736642513892163156194866283386011296589352022963219454379579236741469257437863242491712627197234239133425681 := rfl
  have hBridge31 : (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogP6) = N3.frac (12928383377078608352235178291973944652342179588667668134170063307162673811831444664848044367220838420281424824898107766253654863441381) (4207284925197025126390996658773392049104270698335554521966604331494533266997454663145387424413484257024424379368539991077484161713792921969568744651337690597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1116863628437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17352000661 : Int) * (17352000661 : Int) * (1247384364525461195062969 : Int) = (301091926939344436921 : Int) * 1116863628437 * 1116863628437 := rfl
  have hBridge36 : (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) = N3.frac (301091926939344436921) (1247384364525461195062969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G010082P01LogY ^ 2) = (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogY) := pow_two q11EdgeS000G010082P01LogY
  have hBridge38 : (q11EdgeS000G010082P01LogY ^ 2) = N3.frac (301091926939344436921) (1247384364525461195062969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1247384364525461195062969 - (301091926939344436921 : Int) * 1) * (1247384364525461195062969 : Int) = (1247083272598521850626048 : Int) * 1 * 1247384364525461195062969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G010082P01LogY ^ 2)) = N3.frac (1247083272598521850626048) (1247384364525461195062969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4207284925197025126390996658773392049104270698335554521966604331494533266997454663145387424413484257024424379368539991077484161713792921969568744651337690597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1247384364525461195062969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4206269376532686732857154819185553384525915540426314478480213568631320998960875532198539380264729993003640971538513293098415432101826292971862730695585562624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1247083272598521850626048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12928383377078608352235178291973944652342179588667668134170063307162673811831444664848044367220838420281424824898107766253654863441381 : Int) * 1247384364525461195062969 * (4206269376532686732857154819185553384525915540426314478480213568631320998960875532198539380264729993003640971538513293098415432101826292971862730695585562624 : Int) = (12928383377078608352235178291973944652342179588667668134170063307162673811831444664848044367220838420281424824898107766253654863441381 : Int) * 4207284925197025126390996658773392049104270698335554521966604331494533266997454663145387424413484257024424379368539991077484161713792921969568744651337690597 * (1247083272598521850626048 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogP6) / ((1 : Rat) - (q11EdgeS000G010082P01LogY ^ 2))) = N3.frac (12928383377078608352235178291973944652342179588667668134170063307162673811831444664848044367220838420281424824898107766253654863441381) (4206269376532686732857154819185553384525915540426314478480213568631320998960875532198539380264729993003640971538513293098415432101826292971862730695585562624) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4206269376532686732857154819185553384525915540426314478480213568631320998960875532198539380264729993003640971538513293098415432101826292971862730695585562624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2103134688266343366428577409592776692262957770213157239240106784315660499480437766099269690132364996501820485769256646549207716050913146485931365347792781312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (12928383377078608352235178291973944652342179588667668134170063307162673811831444664848044367220838420281424824898107766253654863441381 : Int) * (2103134688266343366428577409592776692262957770213157239240106784315660499480437766099269690132364996501820485769256646549207716050913146485931365347792781312 : Int) = (12928383377078608352235178291973944652342179588667668134170063307162673811831444664848044367220838420281424824898107766253654863441381 : Int) * 1 * 4206269376532686732857154819185553384525915540426314478480213568631320998960875532198539380264729993003640971538513293098415432101826292971862730695585562624 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogP6) / ((1 : Rat) - (q11EdgeS000G010082P01LogY ^ 2)))) = N3.frac (12928383377078608352235178291973944652342179588667668134170063307162673811831444664848044367220838420281424824898107766253654863441381) (2103134688266343366428577409592776692262957770213157239240106784315660499480437766099269690132364996501820485769256646549207716050913146485931365347792781312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G010082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G010082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G010082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G010082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1134215629099 : Int) * 549755813888 - (567107814549 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G010082P01LogUp - q11EdgeS000G010082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134215629098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (567107814549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1134215629098 : Int) = (1 : Int) * 1099511627776 * (567107814549 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G010082P01LogUp - q11EdgeS000G010082P01LogDown) / q11EdgeS000G010082P01LogDown) = N3.frac (1) (1134215629098) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11687049060738908938840431830476961044557388284977587841798717600522030386375853472346498011313000179790446088780474812307807341595965045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2103134688266343366428577409592776692262957770213157239240106784315660499480437766099269690132364996501820485769256646549207716050913146485931365347792781312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2429120564947626588225006908079657079563716224596196611322323335884587876899905619844656492102881570959602661063491426764334912038804684191250726976700662415360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((363177736142106406381352114287350688312960330012471099757926337565682736551694822239835199381289187752464354604835844095591984204230904 : Int) * 2103134688266343366428577409592776692262957770213157239240106784315660499480437766099269690132364996501820485769256646549207716050913146485931365347792781312 - (12928383377078608352235178291973944652342179588667668134170063307162673811831444664848044367220838420281424824898107766253654863441381 : Int) * 11687049060738908938840431830476961044557388284977587841798717600522030386375853472346498011313000179790446088780474812307807341595965045) * (2429120564947626588225006908079657079563716224596196611322323335884587876899905619844656492102881570959602661063491426764334912038804684191250726976700662415360 : Int) = (75485479953836754164013460895549365713967838764300433311289894677355800976236495549982827225132875205241763899560292009759559131733601645410329864689850036177 : Int) * 11687049060738908938840431830476961044557388284977587841798717600522030386375853472346498011313000179790446088780474812307807341595965045 * 2103134688266343366428577409592776692262957770213157239240106784315660499480437766099269690132364996501820485769256646549207716050913146485931365347792781312 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogP6) / ((1 : Rat) - (q11EdgeS000G010082P01LogY ^ 2))))) = N3.frac (75485479953836754164013460895549365713967838764300433311289894677355800976236495549982827225132875205241763899560292009759559131733601645410329864689850036177) (2429120564947626588225006908079657079563716224596196611322323335884587876899905619844656492102881570959602661063491426764334912038804684191250726976700662415360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G010082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2429120564947626588225006908079657079563716224596196611322323335884587876899905619844656492102881570959602661063491426764334912038804684191250726976700662415360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (231658989424479159185887041862455089527484533748263989574653943623026645364752351746049546442306668373070016962384360004838458255653828066945145318670336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((75485479953836754164013460895549365713967838764300433311289894677355800976236495549982827225132875205241763899560292009759559131733601645410329864689850036177 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2429120564947626588225006908079657079563716224596196611322323335884587876899905619844656492102881570959602661063491426764334912038804684191250726976700662415360) * (231658989424479159185887041862455089527484533748263989574653943623026645364752351746049546442306668373070016962384360004838458255653828066945145318670336000000000000000000000 : Int) = (328346407091245128775403611871173047043845274253999749234613383496001819353998212541334506649853596369145431258147579780069033367728161945809393731974367446255133447791598849 : Int) * 2429120564947626588225006908079657079563716224596196611322323335884587876899905619844656492102881570959602661063491426764334912038804684191250726976700662415360 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogP6) / ((1 : Rat) - (q11EdgeS000G010082P01LogY ^ 2))))) + ((q11EdgeS000G010082P01LogK : Rat) * L2.lo)) = N3.frac (328346407091245128775403611871173047043845274253999749234613383496001819353998212541334506649853596369145431258147579780069033367728161945809393731974367446255133447791598849) (231658989424479159185887041862455089527484533748263989574653943623026645364752351746049546442306668373070016962384360004838458255653828066945145318670336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11687049060738908938840431830476961044557388284977587841798717600522030386375853472346498011313000179790446088780474812307807341595965045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2103134688266343366428577409592776692262957770213157239240106784315660499480437766099269690132364996501820485769256646549207716050913146485931365347792781312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2429120564947626588225006908079657079563716224596196611322323335884587876899905619844656492102881570959602661063491426764334912038804684191250726976700662415360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((363177736142106406381352114287350688312960330012471099757926337565682736551694822239835199381289187752464354604835844095591984204230904 : Int) * 2103134688266343366428577409592776692262957770213157239240106784315660499480437766099269690132364996501820485769256646549207716050913146485931365347792781312 + (12928383377078608352235178291973944652342179588667668134170063307162673811831444664848044367220838420281424824898107766253654863441381 : Int) * 11687049060738908938840431830476961044557388284977587841798717600522030386375853472346498011313000179790446088780474812307807341595965045) * (2429120564947626588225006908079657079563716224596196611322323335884587876899905619844656492102881570959602661063491426764334912038804684191250726976700662415360 : Int) = (75485479953836754164043325461150417299261502026154893123436805112205623289626428396222373001638205842417562882048572146510409223079116274350375807424399626287 : Int) * 11687049060738908938840431830476961044557388284977587841798717600522030386375853472346498011313000179790446088780474812307807341595965045 * 2103134688266343366428577409592776692262957770213157239240106784315660499480437766099269690132364996501820485769256646549207716050913146485931365347792781312 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogP6) / ((1 : Rat) - (q11EdgeS000G010082P01LogY ^ 2))))) = N3.frac (75485479953836754164043325461150417299261502026154893123436805112205623289626428396222373001638205842417562882048572146510409223079116274350375807424399626287) (2429120564947626588225006908079657079563716224596196611322323335884587876899905619844656492102881570959602661063491426764334912038804684191250726976700662415360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2429120564947626588225006908079657079563716224596196611322323335884587876899905619844656492102881570959602661063491426764334912038804684191250726976700662415360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134215629098 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (30748361581615526433227935545312114931186281324002488750915485264361871859492476200565272051935209758982312165360650971700441924541831445458869961730388131840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((75485479953836754164043325461150417299261502026154893123436805112205623289626428396222373001638205842417562882048572146510409223079116274350375807424399626287 : Int) * 1134215629098 + (1 : Int) * 2429120564947626588225006908079657079563716224596196611322323335884587876899905619844656492102881570959602661063491426764334912038804684191250726976700662415360) * (30748361581615526433227935545312114931186281324002488750915485264361871859492476200565272051935209758982312165360650971700441924541831445458869961730388131840 : Int) = (955512404506056057639094857442162835078944090467291970462624074364657963076915377457398495515928681192441521061187778305296725337724521045176872668539968033 : Int) * 2429120564947626588225006908079657079563716224596196611322323335884587876899905619844656492102881570959602661063491426764334912038804684191250726976700662415360 * 1134215629098 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogP6) / ((1 : Rat) - (q11EdgeS000G010082P01LogY ^ 2))))) + ((q11EdgeS000G010082P01LogUp - q11EdgeS000G010082P01LogDown) / q11EdgeS000G010082P01LogDown)) = N3.frac (955512404506056057639094857442162835078944090467291970462624074364657963076915377457398495515928681192441521061187778305296725337724521045176872668539968033) (30748361581615526433227935545312114931186281324002488750915485264361871859492476200565272051935209758982312165360650971700441924541831445458869961730388131840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G010082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (30748361581615526433227935545312114931186281324002488750915485264361871859492476200565272051935209758982312165360650971700441924541831445458869961730388131840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2932392271195938723871987871676646702879551060104607462970303083835780321072814579063918309396286941431266037498536202592891876653845924898039814160384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((955512404506056057639094857442162835078944090467291970462624074364657963076915377457398495515928681192441521061187778305296725337724521045176872668539968033 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 30748361581615526433227935545312114931186281324002488750915485264361871859492476200565272051935209758982312165360650971700441924541831445458869961730388131840) * (2932392271195938723871987871676646702879551060104607462970303083835780321072814579063918309396286941431266037498536202592891876653845924898039814160384000000000000000000000 : Int) = (4156283634068979427364578067425291135286004973255103578505605953281355035321760495195925442325246966051006107714101177858925776925947539143112787801030267643091623759533649 : Int) * 30748361581615526433227935545312114931186281324002488750915485264361871859492476200565272051935209758982312165360650971700441924541831445458869961730388131840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogP6) / ((1 : Rat) - (q11EdgeS000G010082P01LogY ^ 2))))) + ((q11EdgeS000G010082P01LogUp - q11EdgeS000G010082P01LogDown) / q11EdgeS000G010082P01LogDown)) + ((q11EdgeS000G010082P01LogK : Rat) * L2.hi)) = N3.frac (4156283634068979427364578067425291135286004973255103578505605953281355035321760495195925442325246966051006107714101177858925776925947539143112787801030267643091623759533649) (2932392271195938723871987871676646702879551060104607462970303083835780321072814579063918309396286941431266037498536202592891876653845924898039814160384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (231658989424479159185887041862455089527484533748263989574653943623026645364752351746049546442306668373070016962384360004838458255653828066945145318670336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558414346156 : Int) * 231658989424479159185887041862455089527484533748263989574653943623026645364752351746049546442306668373070016962384360004838458255653828066945145318670336000000000000000000000 ≤ (328346407091245128775403611871173047043845274253999749234613383496001819353998212541334506649853596369145431258147579780069033367728161945809393731974367446255133447791598849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186673294951967192912245334866889684597067146581245308477938703895451069933992215030721646870141741877305462717684040913789770886665965960792272387097556577443962881598029824 rfl
  have hInt114 : (328346407091245128775403611871173047043845274253999749234613383496001819353998212541334506649853596369145431258147579780069033367728161945809393731974367446255133447791598849 : Int) * 1099511627776 < ((1558414346156 : Int)+1) * 231658989424479159185887041862455089527484533748263989574653943623026645364752351746049546442306668373070016962384360004838458255653828066945145318670336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44985694472511966273641706995565404930417387167018681096715239727575575430760136715327899572164926495764554244700319091048687368987862106152872931572779422556037118401970175 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogP6) / ((1 : Rat) - (q11EdgeS000G010082P01LogY ^ 2))))) + ((q11EdgeS000G010082P01LogK : Rat) * L2.lo))) = N3.frac (1558414346156) 1099511627776 := root129_rdn_cert (1558414346156 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2932392271195938723871987871676646702879551060104607462970303083835780321072814579063918309396286941431266037498536202592891876653845924898039814160384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558414346158 : Int)-1) * 2932392271195938723871987871676646702879551060104607462970303083835780321072814579063918309396286941431266037498536202592891876653845924898039814160384000000000000000000000 < (4156283634068979427364578067425291135286004973255103578505605953281355035321760495195925442325246966051006107714101177858925776925947539143112787801030267643091623759533649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2273229651882642311414746634692944997132233474173937729560538771024996967290377885489754829783320550247836488031089467314050105027773658963443894056326240955799210635034623 rfl
  have hInt118 : (4156283634068979427364578067425291135286004973255103578505605953281355035321760495195925442325246966051006107714101177858925776925947539143112787801030267643091623759533649 : Int) * 1099511627776 ≤ (1558414346158 : Int) * 2932392271195938723871987871676646702879551060104607462970303083835780321072814579063918309396286941431266037498536202592891876653845924898039814160384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 659162619313296412457241236983701705747317585930669733409764312810783353782436693574163479612966391183429549467446735278841771626072265934595920104057759044200789364965376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogP6) / ((1 : Rat) - (q11EdgeS000G010082P01LogY ^ 2))))) + ((q11EdgeS000G010082P01LogUp - q11EdgeS000G010082P01LogDown) / q11EdgeS000G010082P01LogDown)) + ((q11EdgeS000G010082P01LogK : Rat) * L2.hi))) = N3.frac (1558414346158) 1099511627776 := root129_rup_cert (1558414346158 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G010082P01LogPositive.lo = N3.frac (389603586539) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G010082P01LogPositive.hi = N3.frac (779207173079) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558414346156 : Int) * 274877906944 = (389603586539 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogP6) / ((1 : Rat) - (q11EdgeS000G010082P01LogY ^ 2))))) + ((q11EdgeS000G010082P01LogK : Rat) * L2.lo))) = q11EdgeS000G010082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558414346158 : Int) * 549755813888 = (779207173079 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082P01LogY * q11EdgeS000G010082P01LogP6) / ((1 : Rat) - (q11EdgeS000G010082P01LogY ^ 2))))) + ((q11EdgeS000G010082P01LogUp - q11EdgeS000G010082P01LogDown) / q11EdgeS000G010082P01LogDown)) + ((q11EdgeS000G010082P01LogK : Rat) * L2.hi))) = q11EdgeS000G010082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G010082P01LogValue : QI := ⟨((389603586539 : Rat) / 274877906944), ((779207173079 : Rat) / 549755813888)⟩
theorem q11EdgeS000G010082P01LogValue_exact : logI q11EdgeS000G010082P01LogArgument = q11EdgeS000G010082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G010082P01LogArgument q11EdgeS000G010082P01LogK q11EdgeS000G010082P01LogPositive q11EdgeS000G010082P01LogValue q11EdgeS000G010082P01LogK_exact q11EdgeS000G010082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P01LogArgument = N3.frac (25792423102924664885426334364341008969860529) (6250810776768482474785293283772101506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6250810776768482474785293283772101506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250810776768482474785293283772101506249999 rfl
  have hInt7 : (0 : Int) * 6250810776768482474785293283772101506250000 < (25792423102924664885426334364341008969860529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25792423102924664885426334364341008969860528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G010082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082P01LogPositive.lo = N3.frac (389603586539) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G010082P01LogPositive.hi = N3.frac (779207173079) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G010082P01LogValue.lo = N3.frac (389603586539) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G010082P01LogValue.hi = N3.frac (779207173079) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (389603586539 : Int) * 274877906944 = (389603586539 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G010082P01LogPositive.lo = q11EdgeS000G010082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (779207173079 : Int) * 549755813888 = (779207173079 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G010082P01LogPositive.hi = q11EdgeS000G010082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G010082P01AtanMagnitude : Rat := ((5078414838770018910023 : Rat) / 46106705425000000000)
def q11EdgeS000G010082P01AtanReduced : Rat := ((46106705425000000000 : Rat) / 5078414838770018910023)
def q11EdgeS000G010082P01AtanRatio : Rat := ((46106705425000000000 : Rat) / 5078414838770018910023)
def q11EdgeS000G010082P01AtanDown : Rat := ((4991208905 : Rat) / 549755813888)
def q11EdgeS000G010082P01AtanUp : Rat := ((9982417811 : Rat) / 1099511627776)
def q11EdgeS000G010082P01AtanIndex : Nat := 0
theorem q11EdgeS000G010082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G010082P01AtanArgument = q11EdgeS000G010082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G010082P01AtanArgument = N3.frac (5078414838770018910023) (46106705425000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (46106705425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46106705424999999999 rfl
  have hInt5 : (0 : Int) * 46106705425000000000 ≤ (5078414838770018910023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078414838770018910023 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G010082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G010082P01AtanMagnitude = N3.frac (5078414838770018910023) (46106705425000000000) := rfl
  have hInt8 : (46106705425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46106705425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078414838770018910023 : Int) * 46106705425000000000 = (5078414838770018910023 : Int) * 46106705425000000000 := rfl
  have hBridge11 : q11EdgeS000G010082P01AtanArgument = q11EdgeS000G010082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G010082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G010082P01AtanMagnitude = q11EdgeS000G010082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G010082P01AtanMagnitude = N3.frac (5078414838770018910023) (46106705425000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (46106705425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46106705424999999999 rfl
  have hInt5 : (1 : Int) * 46106705425000000000 < (5078414838770018910023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032308133345018910022 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G010082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (46106705425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5078414838770018910023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078414838770018910023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 46106705425000000000 * (5078414838770018910023 : Int) = (46106705425000000000 : Int) * 1 * (5078414838770018910023 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G010082P01AtanMagnitude) = N3.frac (46106705425000000000) (5078414838770018910023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G010082P01AtanReduced = N3.frac (46106705425000000000) (5078414838770018910023) := rfl
  have hInt14 : (5078414838770018910023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5078414838770018910023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (46106705425000000000 : Int) * 5078414838770018910023 = (46106705425000000000 : Int) * 5078414838770018910023 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G010082P01AtanMagnitude) = q11EdgeS000G010082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G010082P01AtanIndex_exact : atIdx q11EdgeS000G010082P01AtanReduced = q11EdgeS000G010082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G010082P01AtanReduced = N3.frac (46106705425000000000) (5078414838770018910023) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5078414838770018910023 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5078414838770018910022 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (46106705425000000000 : Int) * 8 < (1 : Int) * 5078414838770018910023 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4709561195370018910022 rfl
  have hBridge13 : q11EdgeS000G010082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G010082P01AtanIndex]
theorem q11EdgeS000G010082P01AtanRatio_exact : (q11EdgeS000G010082P01AtanReduced - (q11EdgeS000G010082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G010082P01AtanReduced * ((q11EdgeS000G010082P01AtanIndex : Rat) / 4)) = q11EdgeS000G010082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G010082P01AtanReduced = N3.frac (46106705425000000000) (5078414838770018910023) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G010082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G010082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G010082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G010082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5078414838770018910023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5078414838770018910023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((46106705425000000000 : Int) * 1 - (0 : Int) * 5078414838770018910023) * (5078414838770018910023 : Int) = (46106705425000000000 : Int) * 5078414838770018910023 * 1 := rfl
  have hBridge16 : (q11EdgeS000G010082P01AtanReduced - ((q11EdgeS000G010082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (46106705425000000000) (5078414838770018910023) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5078414838770018910023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46106705425000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5078414838770018910023 * 1 := rfl
  have hBridge22 : (q11EdgeS000G010082P01AtanReduced * ((q11EdgeS000G010082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G010082P01AtanReduced * ((q11EdgeS000G010082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5078414838770018910023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5078414838770018910023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (46106705425000000000 : Int) * 1 * (5078414838770018910023 : Int) = (46106705425000000000 : Int) * 5078414838770018910023 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082P01AtanReduced - ((q11EdgeS000G010082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082P01AtanReduced * ((q11EdgeS000G010082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (46106705425000000000) (5078414838770018910023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G010082P01AtanRatio = N3.frac (46106705425000000000) (5078414838770018910023) := rfl
  have hInt35 : (5078414838770018910023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5078414838770018910023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (46106705425000000000 : Int) * 5078414838770018910023 = (46106705425000000000 : Int) * 5078414838770018910023 := rfl
  have hBridge38 : ((q11EdgeS000G010082P01AtanReduced - ((q11EdgeS000G010082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082P01AtanReduced * ((q11EdgeS000G010082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G010082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G010082P01AtanDown_exact : rdn q11EdgeS000G010082P01AtanRatio = q11EdgeS000G010082P01AtanDown := by
  have hBridge1 : q11EdgeS000G010082P01AtanRatio = N3.frac (46106705425000000000) (5078414838770018910023) := rfl
  have hInt2 : 0 < (5078414838770018910023 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9982417810 : Int) * 5078414838770018910023 ≤ (46106705425000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124164623349617290370 rfl
  have hInt4 : (46106705425000000000 : Int) * 1099511627776 < ((9982417810 : Int)+1) * 5078414838770018910023 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4954250215420401619652 rfl
  have hBridge5 : (rdn q11EdgeS000G010082P01AtanRatio) = N3.frac (9982417810) 1099511627776 := root129_rdn_cert (9982417810 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082P01AtanDown = N3.frac (4991208905) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9982417810 : Int) * 549755813888 = (4991208905 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G010082P01AtanRatio) = q11EdgeS000G010082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G010082P01AtanUp_exact : rup q11EdgeS000G010082P01AtanRatio = q11EdgeS000G010082P01AtanUp := by
  have hBridge1 : q11EdgeS000G010082P01AtanRatio = N3.frac (46106705425000000000) (5078414838770018910023) := rfl
  have hInt2 : 0 < (5078414838770018910023 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9982417811 : Int)-1) * 5078414838770018910023 < (46106705425000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124164623349617290369 rfl
  have hInt4 : (46106705425000000000 : Int) * 1099511627776 ≤ (9982417811 : Int) * 5078414838770018910023 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4954250215420401619653 rfl
  have hBridge5 : (rup q11EdgeS000G010082P01AtanRatio) = N3.frac (9982417811) 1099511627776 := root129_rup_cert (9982417811 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082P01AtanUp = N3.frac (9982417811) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9982417811 : Int) * 1099511627776 = (9982417811 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G010082P01AtanRatio) = q11EdgeS000G010082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G010082P01AtanH0 : Rat := ((1747509765623360713716901211399989025670885313185475298512653287231252695828447844971757022257613132330561384418729909457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS000G010082P01AtanH1 : Rat := ((1927299235432222246654687846720741090961091425194284265331186417121956276479549753915605520923391 : Rat) / (693 * 2 ^ 312))
def q11EdgeS000G010082P01AtanH2 : Rat := ((19130514536757689410879925161031350264328093170205102859500132103162363637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G010082P01AtanH3 : Rat := ((9042461668582540524090074141795918187119849639839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G010082P01AtanH4 : Rat := ((3324321794443230068750759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G010082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082P01AtanP1 : Rat := ((24912166333351299025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G010082P01AtanP2 : Rat := ((620616031420561906375964861654965950625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G010082P01AtanP3 : Rat := ((15460889803893414294699022629573863156755114732987760640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G010082P01AtanP4 : Rat := ((385164258456207883426562129566123953188686105069141469101902372728109937890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G010082P01AtanP5 : Rat := ((9595276072322960416808903596755041979150557000992697813516408991812603686626120772601912119140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G010082P01AtanP6 : Rat := ((239039113528135338727331300957262126285855233469437395051381855202900364507363928927428465672827061458167910400390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G010082P01AtanH6_exact : hsum (-q11EdgeS000G010082P01AtanDown ^ 2) 6 0 = q11EdgeS000G010082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G010082P01AtanDown = N3.frac (4991208905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4991208905 : Int) * (4991208905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24912166333351299025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P01AtanDown ^ 2) = (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) := pow_two q11EdgeS000G010082P01AtanDown
  have hBridge8 : (q11EdgeS000G010082P01AtanDown ^ 2) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P01AtanDown ^ 2)) = N3.frac (-24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G010082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G010082P01AtanH5_exact : hsum (-q11EdgeS000G010082P01AtanDown ^ 2) 5 1 = q11EdgeS000G010082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G010082P01AtanDown = N3.frac (4991208905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4991208905 : Int) * (4991208905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24912166333351299025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P01AtanDown ^ 2) = (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) := pow_two q11EdgeS000G010082P01AtanDown
  have hBridge8 : (q11EdgeS000G010082P01AtanDown ^ 2) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P01AtanDown ^ 2)) = N3.frac (-24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-24912166333351299025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P01AtanDown ^ 2)) * q11EdgeS000G010082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082P01AtanDown ^ 2)) * q11EdgeS000G010082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082P01AtanDown ^ 2)) * q11EdgeS000G010082P01AtanH6)) = q11EdgeS000G010082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P01AtanDown ^ 2) 5 0 q11EdgeS000G010082P01AtanH6 q11EdgeS000G010082P01AtanH5 q11EdgeS000G010082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2ce81ae83edcab8d : q11EdgeS000G010082P01AtanH4 = N3.frac (3324321794443230068750759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G010082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P01AtanH4_exact : hsum (-q11EdgeS000G010082P01AtanDown ^ 2) 4 2 = q11EdgeS000G010082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G010082P01AtanDown = N3.frac (4991208905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4991208905 : Int) * (4991208905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24912166333351299025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P01AtanDown ^ 2) = (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) := pow_two q11EdgeS000G010082P01AtanDown
  have hBridge8 : (q11EdgeS000G010082P01AtanDown ^ 2) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P01AtanDown ^ 2)) = N3.frac (-24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P01AtanH4 = N3.frac (3324321794443230068750759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2ce81ae83edcab8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-24912166333351299025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-24912166333351299025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P01AtanDown ^ 2)) * q11EdgeS000G010082P01AtanH5) = N3.frac (-24912166333351299025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-24912166333351299025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324321794443230068750759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082P01AtanDown ^ 2)) * q11EdgeS000G010082P01AtanH5)) = N3.frac (3324321794443230068750759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324321794443230068750759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324321794443230068750759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082P01AtanDown ^ 2)) * q11EdgeS000G010082P01AtanH5)) = q11EdgeS000G010082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P01AtanDown ^ 2) 4 1 q11EdgeS000G010082P01AtanH5 q11EdgeS000G010082P01AtanH4 q11EdgeS000G010082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3419f4078a7ba7fd : q11EdgeS000G010082P01AtanH3 = N3.frac (9042461668582540524090074141795918187119849639839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G010082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P01AtanH3_exact : hsum (-q11EdgeS000G010082P01AtanDown ^ 2) 3 3 = q11EdgeS000G010082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G010082P01AtanDown = N3.frac (4991208905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4991208905 : Int) * (4991208905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24912166333351299025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P01AtanDown ^ 2) = (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) := pow_two q11EdgeS000G010082P01AtanDown
  have hBridge8 : (q11EdgeS000G010082P01AtanDown ^ 2) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P01AtanDown ^ 2)) = N3.frac (-24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P01AtanH3 = N3.frac (9042461668582540524090074141795918187119849639839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3419f4078a7ba7fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P01AtanH4 = N3.frac (3324321794443230068750759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2ce81ae83edcab8d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-24912166333351299025 : Int) * (3324321794443230068750759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-82816057488754613603680090868999571604709975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P01AtanDown ^ 2)) * q11EdgeS000G010082P01AtanH4) = N3.frac (-82816057488754613603680090868999571604709975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-82816057488754613603680090868999571604709975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042461668582540524090074141795918187119849639839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082P01AtanDown ^ 2)) * q11EdgeS000G010082P01AtanH4)) = N3.frac (9042461668582540524090074141795918187119849639839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042461668582540524090074141795918187119849639839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042461668582540524090074141795918187119849639839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082P01AtanDown ^ 2)) * q11EdgeS000G010082P01AtanH4)) = q11EdgeS000G010082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P01AtanDown ^ 2) 3 2 q11EdgeS000G010082P01AtanH4 q11EdgeS000G010082P01AtanH3 q11EdgeS000G010082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e10928f9c31e2d7e : q11EdgeS000G010082P01AtanH2 = N3.frac (19130514536757689410879925161031350264328093170205102859500132103162363637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G010082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P01AtanH2_exact : hsum (-q11EdgeS000G010082P01AtanDown ^ 2) 2 4 = q11EdgeS000G010082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G010082P01AtanDown = N3.frac (4991208905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4991208905 : Int) * (4991208905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24912166333351299025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P01AtanDown ^ 2) = (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) := pow_two q11EdgeS000G010082P01AtanDown
  have hBridge8 : (q11EdgeS000G010082P01AtanDown ^ 2) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P01AtanDown ^ 2)) = N3.frac (-24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P01AtanH2 = N3.frac (19130514536757689410879925161031350264328093170205102859500132103162363637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e10928f9c31e2d7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P01AtanH3 = N3.frac (9042461668582540524090074141795918187119849639839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3419f4078a7ba7fd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-24912166333351299025 : Int) * (9042461668582540524090074141795918187119849639839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-225267309150681577843617840112857973276180130241734282077009041856975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P01AtanDown ^ 2)) * q11EdgeS000G010082P01AtanH3) = N3.frac (-225267309150681577843617840112857973276180130241734282077009041856975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-225267309150681577843617840112857973276180130241734282077009041856975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130514536757689410879925161031350264328093170205102859500132103162363637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082P01AtanDown ^ 2)) * q11EdgeS000G010082P01AtanH3)) = N3.frac (19130514536757689410879925161031350264328093170205102859500132103162363637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130514536757689410879925161031350264328093170205102859500132103162363637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130514536757689410879925161031350264328093170205102859500132103162363637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082P01AtanDown ^ 2)) * q11EdgeS000G010082P01AtanH3)) = q11EdgeS000G010082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P01AtanDown ^ 2) 2 3 q11EdgeS000G010082P01AtanH3 q11EdgeS000G010082P01AtanH2 q11EdgeS000G010082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2e300a37c20997da : q11EdgeS000G010082P01AtanH1 = N3.frac (1927299235432222246654687846720741090961091425194284265331186417121956276479549753915605520923391) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G010082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P01AtanH1_exact : hsum (-q11EdgeS000G010082P01AtanDown ^ 2) 1 5 = q11EdgeS000G010082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G010082P01AtanDown = N3.frac (4991208905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4991208905 : Int) * (4991208905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24912166333351299025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P01AtanDown ^ 2) = (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) := pow_two q11EdgeS000G010082P01AtanDown
  have hBridge8 : (q11EdgeS000G010082P01AtanDown ^ 2) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P01AtanDown ^ 2)) = N3.frac (-24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P01AtanH1 = N3.frac (1927299235432222246654687846720741090961091425194284265331186417121956276479549753915605520923391) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e300a37c20997da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P01AtanH2 = N3.frac (19130514536757689410879925161031350264328093170205102859500132103162363637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e10928f9c31e2d7e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-24912166333351299025 : Int) * (19130514536757689410879925161031350264328093170205102859500132103162363637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-95316512036460506445020955690699949942733650976632550714408686374804205325117394176674710785 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P01AtanDown ^ 2)) * q11EdgeS000G010082P01AtanH2) = N3.frac (-95316512036460506445020955690699949942733650976632550714408686374804205325117394176674710785) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-95316512036460506445020955690699949942733650976632550714408686374804205325117394176674710785 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1927299235432222246654687846720741090961091425194284265331186417121956276479549753915605520923391 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082P01AtanDown ^ 2)) * q11EdgeS000G010082P01AtanH2)) = N3.frac (1927299235432222246654687846720741090961091425194284265331186417121956276479549753915605520923391) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1927299235432222246654687846720741090961091425194284265331186417121956276479549753915605520923391 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1927299235432222246654687846720741090961091425194284265331186417121956276479549753915605520923391 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082P01AtanDown ^ 2)) * q11EdgeS000G010082P01AtanH2)) = q11EdgeS000G010082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P01AtanDown ^ 2) 1 4 q11EdgeS000G010082P01AtanH2 q11EdgeS000G010082P01AtanH1 q11EdgeS000G010082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f8460b659f3b67a6 : q11EdgeS000G010082P01AtanH0 = N3.frac (1747509765623360713716901211399989025670885313185475298512653287231252695828447844971757022257613132330561384418729909457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G010082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P01AtanH0_exact : hsum (-q11EdgeS000G010082P01AtanDown ^ 2) 0 6 = q11EdgeS000G010082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G010082P01AtanDown = N3.frac (4991208905) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4991208905 : Int) * (4991208905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24912166333351299025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P01AtanDown ^ 2) = (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) := pow_two q11EdgeS000G010082P01AtanDown
  have hBridge8 : (q11EdgeS000G010082P01AtanDown ^ 2) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P01AtanDown ^ 2)) = N3.frac (-24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P01AtanH0 = N3.frac (1747509765623360713716901211399989025670885313185475298512653287231252695828447844971757022257613132330561384418729909457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f8460b659f3b67a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P01AtanH1 = N3.frac (1927299235432222246654687846720741090961091425194284265331186417121956276479549753915605520923391) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e300a37c20997da
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-24912166333351299025 : Int) * (1927299235432222246654687846720741090961091425194284265331186417121956276479549753915605520923391 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-48013199127228306098775121580533812011282938208192104189421833853556180996440065688514679042646170494180207357993775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P01AtanDown ^ 2)) * q11EdgeS000G010082P01AtanH1) = N3.frac (-48013199127228306098775121580533812011282938208192104189421833853556180996440065688514679042646170494180207357993775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-48013199127228306098775121580533812011282938208192104189421833853556180996440065688514679042646170494180207357993775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747509765623360713716901211399989025670885313185475298512653287231252695828447844971757022257613132330561384418729909457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082P01AtanDown ^ 2)) * q11EdgeS000G010082P01AtanH1)) = N3.frac (1747509765623360713716901211399989025670885313185475298512653287231252695828447844971757022257613132330561384418729909457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747509765623360713716901211399989025670885313185475298512653287231252695828447844971757022257613132330561384418729909457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747509765623360713716901211399989025670885313185475298512653287231252695828447844971757022257613132330561384418729909457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082P01AtanDown ^ 2)) * q11EdgeS000G010082P01AtanH1)) = q11EdgeS000G010082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P01AtanDown ^ 2) 0 5 q11EdgeS000G010082P01AtanH1 q11EdgeS000G010082P01AtanH0 q11EdgeS000G010082P01AtanH1_exact hBridge33
theorem q11EdgeS000G010082P01AtanP0_exact : (q11EdgeS000G010082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G010082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G010082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_423c7940cdeb1021 : q11EdgeS000G010082P01AtanP1 = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G010082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P01AtanP1_exact : (q11EdgeS000G010082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G010082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G010082P01AtanP1 = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_423c7940cdeb1021
  have hBridge2 : q11EdgeS000G010082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082P01AtanDown = N3.frac (4991208905) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4991208905 : Int) * (4991208905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24912166333351299025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P01AtanDown ^ 2) = (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) := pow_two q11EdgeS000G010082P01AtanDown
  have hBridge10 : (q11EdgeS000G010082P01AtanDown ^ 2) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (24912166333351299025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24912166333351299025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P01AtanP0 * (q11EdgeS000G010082P01AtanDown ^ 2)) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24912166333351299025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (24912166333351299025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P01AtanP0 * (q11EdgeS000G010082P01AtanDown ^ 2)) = q11EdgeS000G010082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P01AtanDown ^ 2) 0 q11EdgeS000G010082P01AtanP0 q11EdgeS000G010082P01AtanP1 q11EdgeS000G010082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_086bde7432f77243 : q11EdgeS000G010082P01AtanP2 = N3.frac (620616031420561906375964861654965950625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G010082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P01AtanP2_exact : (q11EdgeS000G010082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G010082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G010082P01AtanP2 = N3.frac (620616031420561906375964861654965950625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_086bde7432f77243
  have hBridge2 : q11EdgeS000G010082P01AtanP1 = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_423c7940cdeb1021
  have hBridge3 : q11EdgeS000G010082P01AtanDown = N3.frac (4991208905) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4991208905 : Int) * (4991208905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24912166333351299025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P01AtanDown ^ 2) = (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) := pow_two q11EdgeS000G010082P01AtanDown
  have hBridge10 : (q11EdgeS000G010082P01AtanDown ^ 2) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24912166333351299025 : Int) * (24912166333351299025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (620616031420561906375964861654965950625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P01AtanP1 * (q11EdgeS000G010082P01AtanDown ^ 2)) = N3.frac (620616031420561906375964861654965950625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (620616031420561906375964861654965950625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (620616031420561906375964861654965950625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P01AtanP1 * (q11EdgeS000G010082P01AtanDown ^ 2)) = q11EdgeS000G010082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P01AtanDown ^ 2) 1 q11EdgeS000G010082P01AtanP1 q11EdgeS000G010082P01AtanP2 q11EdgeS000G010082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a46656aa722debd5 : q11EdgeS000G010082P01AtanP3 = N3.frac (15460889803893414294699022629573863156755114732987760640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G010082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P01AtanP3_exact : (q11EdgeS000G010082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G010082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G010082P01AtanP3 = N3.frac (15460889803893414294699022629573863156755114732987760640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a46656aa722debd5
  have hBridge2 : q11EdgeS000G010082P01AtanP2 = N3.frac (620616031420561906375964861654965950625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_086bde7432f77243
  have hBridge3 : q11EdgeS000G010082P01AtanDown = N3.frac (4991208905) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4991208905 : Int) * (4991208905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24912166333351299025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P01AtanDown ^ 2) = (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) := pow_two q11EdgeS000G010082P01AtanDown
  have hBridge10 : (q11EdgeS000G010082P01AtanDown ^ 2) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (620616031420561906375964861654965950625 : Int) * (24912166333351299025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (15460889803893414294699022629573863156755114732987760640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P01AtanP2 * (q11EdgeS000G010082P01AtanDown ^ 2)) = N3.frac (15460889803893414294699022629573863156755114732987760640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15460889803893414294699022629573863156755114732987760640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (15460889803893414294699022629573863156755114732987760640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P01AtanP2 * (q11EdgeS000G010082P01AtanDown ^ 2)) = q11EdgeS000G010082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P01AtanDown ^ 2) 2 q11EdgeS000G010082P01AtanP2 q11EdgeS000G010082P01AtanP3 q11EdgeS000G010082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e7f886952b324c74 : q11EdgeS000G010082P01AtanP4 = N3.frac (385164258456207883426562129566123953188686105069141469101902372728109937890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G010082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P01AtanP4_exact : (q11EdgeS000G010082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G010082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G010082P01AtanP4 = N3.frac (385164258456207883426562129566123953188686105069141469101902372728109937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e7f886952b324c74
  have hBridge2 : q11EdgeS000G010082P01AtanP3 = N3.frac (15460889803893414294699022629573863156755114732987760640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a46656aa722debd5
  have hBridge3 : q11EdgeS000G010082P01AtanDown = N3.frac (4991208905) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4991208905 : Int) * (4991208905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24912166333351299025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P01AtanDown ^ 2) = (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) := pow_two q11EdgeS000G010082P01AtanDown
  have hBridge10 : (q11EdgeS000G010082P01AtanDown ^ 2) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15460889803893414294699022629573863156755114732987760640625 : Int) * (24912166333351299025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (385164258456207883426562129566123953188686105069141469101902372728109937890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P01AtanP3 * (q11EdgeS000G010082P01AtanDown ^ 2)) = N3.frac (385164258456207883426562129566123953188686105069141469101902372728109937890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (385164258456207883426562129566123953188686105069141469101902372728109937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (385164258456207883426562129566123953188686105069141469101902372728109937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P01AtanP3 * (q11EdgeS000G010082P01AtanDown ^ 2)) = q11EdgeS000G010082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P01AtanDown ^ 2) 3 q11EdgeS000G010082P01AtanP3 q11EdgeS000G010082P01AtanP4 q11EdgeS000G010082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0fbbc5e11b8f049b : q11EdgeS000G010082P01AtanP5 = N3.frac (9595276072322960416808903596755041979150557000992697813516408991812603686626120772601912119140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G010082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P01AtanP5_exact : (q11EdgeS000G010082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G010082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G010082P01AtanP5 = N3.frac (9595276072322960416808903596755041979150557000992697813516408991812603686626120772601912119140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0fbbc5e11b8f049b
  have hBridge2 : q11EdgeS000G010082P01AtanP4 = N3.frac (385164258456207883426562129566123953188686105069141469101902372728109937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e7f886952b324c74
  have hBridge3 : q11EdgeS000G010082P01AtanDown = N3.frac (4991208905) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4991208905 : Int) * (4991208905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24912166333351299025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P01AtanDown ^ 2) = (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) := pow_two q11EdgeS000G010082P01AtanDown
  have hBridge10 : (q11EdgeS000G010082P01AtanDown ^ 2) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (385164258456207883426562129566123953188686105069141469101902372728109937890625 : Int) * (24912166333351299025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (9595276072322960416808903596755041979150557000992697813516408991812603686626120772601912119140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P01AtanP4 * (q11EdgeS000G010082P01AtanDown ^ 2)) = N3.frac (9595276072322960416808903596755041979150557000992697813516408991812603686626120772601912119140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9595276072322960416808903596755041979150557000992697813516408991812603686626120772601912119140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (9595276072322960416808903596755041979150557000992697813516408991812603686626120772601912119140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P01AtanP4 * (q11EdgeS000G010082P01AtanDown ^ 2)) = q11EdgeS000G010082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P01AtanDown ^ 2) 4 q11EdgeS000G010082P01AtanP4 q11EdgeS000G010082P01AtanP5 q11EdgeS000G010082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f7fad3e53bb9ec11 : q11EdgeS000G010082P01AtanP6 = N3.frac (239039113528135338727331300957262126285855233469437395051381855202900364507363928927428465672827061458167910400390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G010082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P01AtanP6_exact : (q11EdgeS000G010082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G010082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G010082P01AtanP6 = N3.frac (239039113528135338727331300957262126285855233469437395051381855202900364507363928927428465672827061458167910400390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f7fad3e53bb9ec11
  have hBridge2 : q11EdgeS000G010082P01AtanP5 = N3.frac (9595276072322960416808903596755041979150557000992697813516408991812603686626120772601912119140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0fbbc5e11b8f049b
  have hBridge3 : q11EdgeS000G010082P01AtanDown = N3.frac (4991208905) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4991208905 : Int) * (4991208905 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (24912166333351299025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P01AtanDown ^ 2) = (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanDown) := pow_two q11EdgeS000G010082P01AtanDown
  have hBridge10 : (q11EdgeS000G010082P01AtanDown ^ 2) = N3.frac (24912166333351299025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9595276072322960416808903596755041979150557000992697813516408991812603686626120772601912119140625 : Int) * (24912166333351299025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (239039113528135338727331300957262126285855233469437395051381855202900364507363928927428465672827061458167910400390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P01AtanP5 * (q11EdgeS000G010082P01AtanDown ^ 2)) = N3.frac (239039113528135338727331300957262126285855233469437395051381855202900364507363928927428465672827061458167910400390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (239039113528135338727331300957262126285855233469437395051381855202900364507363928927428465672827061458167910400390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (239039113528135338727331300957262126285855233469437395051381855202900364507363928927428465672827061458167910400390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P01AtanP5 * (q11EdgeS000G010082P01AtanDown ^ 2)) = q11EdgeS000G010082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P01AtanDown ^ 2) 5 q11EdgeS000G010082P01AtanP5 q11EdgeS000G010082P01AtanP6 q11EdgeS000G010082P01AtanP5_exact hBridge19
def q11EdgeS000G010082P01AtanSeries : QI := ⟨((34269547734815355568193503315767563052526052648586042366089776447428730109146976568823047051877625820851678349753495705000480370049108392632023729720996995 : Rat) / (9009 * 2 ^ 507)), ((34269547738248440613334712734595863682481245607094260204040222545781757799725900367058026026608745165168088230928458213647912767390012743184078712914889597 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G010082P01AtanShifted : QI := ⟨((34269547734815355568193503315767563052526052648586042366089776447428730109146976568823047051877625820851678349753495705000480370049108392632023729720996995 : Rat) / (9009 * 2 ^ 507)), ((34269547738248440613334712734595863682481245607094260204040222545781757799725900367058026026608745165168088230928458213647912767390012743184078712914889597 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G010082P01AtanPositive : QI := ⟨((562195008730663182588552976226706136826653819538066762792132573421707938544421932478022107752281419450323217318012421985184742583303585403541039172516873941777433343069971 : Rat) / (859165191650390625 * 2 ^ 507)), ((562195008730990587093711857800403375708566283831059251264673912546554043064379484990834621425366568805818686721155729448046922225524676207218994749632495200117425817743597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G010082P01AtanValue : QI := ⟨((1717126682629 : Rat) / 1099511627776), ((1717126682631 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6807bf127eaa1344 : q11EdgeS000G010082P01AtanSeries.lo = N3.frac (34269547734815355568193503315767563052526052648586042366089776447428730109146976568823047051877625820851678349753495705000480370049108392632023729720996995) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f1a9affa957c78b9 : q11EdgeS000G010082P01AtanSeries.hi = N3.frac (34269547738248440613334712734595863682481245607094260204040222545781757799725900367058026026608745165168088230928458213647912767390012743184078712914889597) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P01AtanSeries_exact : atser q11EdgeS000G010082P01AtanRatio = q11EdgeS000G010082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G010082P01AtanRatio q11EdgeS000G010082P01AtanDown q11EdgeS000G010082P01AtanUp q11EdgeS000G010082P01AtanH0 q11EdgeS000G010082P01AtanP6 q11EdgeS000G010082P01AtanSeries
    q11EdgeS000G010082P01AtanDown_exact q11EdgeS000G010082P01AtanUp_exact q11EdgeS000G010082P01AtanH0_exact q11EdgeS000G010082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P01AtanDown = N3.frac (4991208905) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G010082P01AtanUp = N3.frac (9982417811) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G010082P01AtanH0 = N3.frac (1747509765623360713716901211399989025670885313185475298512653287231252695828447844971757022257613132330561384418729909457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f8460b659f3b67a6
  have hBridge7 : q11EdgeS000G010082P01AtanP6 = N3.frac (239039113528135338727331300957262126285855233469437395051381855202900364507363928927428465672827061458167910400390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f7fad3e53bb9ec11
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (4991208905 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4991208905 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G010082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (4991208905 : Int) * (1747509765623360713716901211399989025670885313185475298512653287231252695828447844971757022257613132330561384418729909457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (8722186303753780870330952975344912741830796374405058226593888342406151249724205236151093122988481870133241385559892972871622114585 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanH0) = N3.frac (8722186303753780870330952975344912741830796374405058226593888342406151249724205236151093122988481870133241385559892972871622114585) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4991208905 : Int) * (239039113528135338727331300957262126285855233469437395051381855202900364507363928927428465672827061458167910400390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1193094152084935070701047356223121749137195216833509971520460048244136881156900780138368056616701245674989959375671802978515625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanP6) = N3.frac (1193094152084935070701047356223121749137195216833509971520460048244136881156900780138368056616701245674989959375671802978515625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1193094152084935070701047356223121749137195216833509971520460048244136881156900780138368056616701245674989959375671802978515625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1193094152084935070701047356223121749137195216833509971520460048244136881156900780138368056616701245674989959375671802978515625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanP6) / (13 : Rat)) = N3.frac (1193094152084935070701047356223121749137195216833509971520460048244136881156900780138368056616701245674989959375671802978515625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((8722186303753780870330952975344912741830796374405058226593888342406151249724205236151093122988481870133241385559892972871622114585 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1193094152084935070701047356223121749137195216833509971520460048244136881156900780138368056616701245674989959375671802978515625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (34269547734815355568193503315767563052526052648586042366089776447428730109146976568823047051877625820851678349753495705000480370049108392632023729720996995 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanH0) - ((q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanP6) / (13 : Rat))) = N3.frac (34269547734815355568193503315767563052526052648586042366089776447428730109146976568823047051877625820851678349753495705000480370049108392632023729720996995) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((8722186303753780870330952975344912741830796374405058226593888342406151249724205236151093122988481870133241385559892972871622114585 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1193094152084935070701047356223121749137195216833509971520460048244136881156900780138368056616701245674989959375671802978515625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (34269547734815355568193504969396057842246060640237678091336520751581300640391797096180673918251343104316159621531622175748406875585192087313142657943653245 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanH0) + ((q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanP6) / (13 : Rat))) = N3.frac (34269547734815355568193504969396057842246060640237678091336520751581300640391797096180673918251343104316159621531622175748406875585192087313142657943653245) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9982417811 : Int) * 549755813888 - (4991208905 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G010082P01AtanUp - q11EdgeS000G010082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((34269547734815355568193504969396057842246060640237678091336520751581300640391797096180673918251343104316159621531622175748406875585192087313142657943653245 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (34269547738248440613334712734595863682481245607094260204040222545781757799725900367058026026608745165168088230928458213647912767390012743184078712914889597 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanH0) + ((q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G010082P01AtanUp - q11EdgeS000G010082P01AtanDown)) = N3.frac (34269547738248440613334712734595863682481245607094260204040222545781757799725900367058026026608745165168088230928458213647912767390012743184078712914889597) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G010082P01AtanSeries.lo = N3.frac (34269547734815355568193503315767563052526052648586042366089776447428730109146976568823047051877625820851678349753495705000480370049108392632023729720996995) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6807bf127eaa1344
  have hBridge52 : q11EdgeS000G010082P01AtanSeries.hi = N3.frac (34269547738248440613334712734595863682481245607094260204040222545781757799725900367058026026608745165168088230928458213647912767390012743184078712914889597) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1a9affa957c78b9
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (34269547734815355568193503315767563052526052648586042366089776447428730109146976568823047051877625820851678349753495705000480370049108392632023729720996995 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (34269547734815355568193503315767563052526052648586042366089776447428730109146976568823047051877625820851678349753495705000480370049108392632023729720996995 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanH0) - ((q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanP6) / (13 : Rat))) = q11EdgeS000G010082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (34269547738248440613334712734595863682481245607094260204040222545781757799725900367058026026608745165168088230928458213647912767390012743184078712914889597 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (34269547738248440613334712734595863682481245607094260204040222545781757799725900367058026026608745165168088230928458213647912767390012743184078712914889597 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanH0) + ((q11EdgeS000G010082P01AtanDown * q11EdgeS000G010082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G010082P01AtanUp - q11EdgeS000G010082P01AtanDown)) = q11EdgeS000G010082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3e2f58fa0dab11d3 : q11EdgeS000G010082P01AtanShifted.lo = N3.frac (34269547734815355568193503315767563052526052648586042366089776447428730109146976568823047051877625820851678349753495705000480370049108392632023729720996995) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c51fb03dca07e4ce : q11EdgeS000G010082P01AtanShifted.hi = N3.frac (34269547738248440613334712734595863682481245607094260204040222545781757799725900367058026026608745165168088230928458213647912767390012743184078712914889597) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P01AtanShifted_exact : atanS q11EdgeS000G010082P01AtanReduced = q11EdgeS000G010082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G010082P01AtanReduced q11EdgeS000G010082P01AtanRatio q11EdgeS000G010082P01AtanIndex q11EdgeS000G010082P01AtanSeries q11EdgeS000G010082P01AtanShifted
    q11EdgeS000G010082P01AtanIndex_exact q11EdgeS000G010082P01AtanRatio_exact q11EdgeS000G010082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P01AtanSeries.lo = N3.frac (34269547734815355568193503315767563052526052648586042366089776447428730109146976568823047051877625820851678349753495705000480370049108392632023729720996995) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6807bf127eaa1344
  have hBridge5 : q11EdgeS000G010082P01AtanSeries.hi = N3.frac (34269547738248440613334712734595863682481245607094260204040222545781757799725900367058026026608745165168088230928458213647912767390012743184078712914889597) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f1a9affa957c78b9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (34269547734815355568193503315767563052526052648586042366089776447428730109146976568823047051877625820851678349753495705000480370049108392632023729720996995 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (34269547734815355568193503315767563052526052648586042366089776447428730109146976568823047051877625820851678349753495705000480370049108392632023729720996995 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G010082P01AtanSeries.lo) = N3.frac (34269547734815355568193503315767563052526052648586042366089776447428730109146976568823047051877625820851678349753495705000480370049108392632023729720996995) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (34269547738248440613334712734595863682481245607094260204040222545781757799725900367058026026608745165168088230928458213647912767390012743184078712914889597 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (34269547738248440613334712734595863682481245607094260204040222545781757799725900367058026026608745165168088230928458213647912767390012743184078712914889597 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G010082P01AtanSeries.hi) = N3.frac (34269547738248440613334712734595863682481245607094260204040222545781757799725900367058026026608745165168088230928458213647912767390012743184078712914889597) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G010082P01AtanShifted.lo = N3.frac (34269547734815355568193503315767563052526052648586042366089776447428730109146976568823047051877625820851678349753495705000480370049108392632023729720996995) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e2f58fa0dab11d3
  have hBridge17 : q11EdgeS000G010082P01AtanShifted.hi = N3.frac (34269547738248440613334712734595863682481245607094260204040222545781757799725900367058026026608745165168088230928458213647912767390012743184078712914889597) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c51fb03dca07e4ce
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (34269547734815355568193503315767563052526052648586042366089776447428730109146976568823047051877625820851678349753495705000480370049108392632023729720996995 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (34269547734815355568193503315767563052526052648586042366089776447428730109146976568823047051877625820851678349753495705000480370049108392632023729720996995 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G010082P01AtanSeries.lo) = q11EdgeS000G010082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (34269547738248440613334712734595863682481245607094260204040222545781757799725900367058026026608745165168088230928458213647912767390012743184078712914889597 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (34269547738248440613334712734595863682481245607094260204040222545781757799725900367058026026608745165168088230928458213647912767390012743184078712914889597 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G010082P01AtanSeries.hi) = q11EdgeS000G010082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G010082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1594c4565c5617b7 : q11EdgeS000G010082P01AtanPositive.lo = N3.frac (562195008730663182588552976226706136826653819538066762792132573421707938544421932478022107752281419450323217318012421985184742583303585403541039172516873941777433343069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e208dcc28a8332f : q11EdgeS000G010082P01AtanPositive.hi = N3.frac (562195008730990587093711857800403375708566283831059251264673912546554043064379484990834621425366568805818686721155729448046922225524676207218994749632495200117425817743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G010082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P01AtanPositive_exact : atanP q11EdgeS000G010082P01AtanMagnitude = q11EdgeS000G010082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G010082P01AtanMagnitude q11EdgeS000G010082P01AtanReduced q11EdgeS000G010082P01AtanShifted q11EdgeS000G010082P01AtanPositive
    q11EdgeS000G010082P01AtanReduced_exact q11EdgeS000G010082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P01AtanMagnitude = N3.frac (5078414838770018910023) (46106705425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46106705425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46106705424999999999 rfl
  have hInt7 : (1 : Int) * 46106705425000000000 < (5078414838770018910023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032308133345018910022 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G010082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G010082P01AtanShifted.lo = N3.frac (34269547734815355568193503315767563052526052648586042366089776447428730109146976568823047051877625820851678349753495705000480370049108392632023729720996995) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e2f58fa0dab11d3
  have hBridge24 : q11EdgeS000G010082P01AtanShifted.hi = N3.frac (34269547738248440613334712734595863682481245607094260204040222545781757799725900367058026026608745165168088230928458213647912767390012743184078712914889597) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c51fb03dca07e4ce
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (34269547738248440613334712734595863682481245607094260204040222545781757799725900367058026026608745165168088230928458213647912767390012743184078712914889597 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (562195008730663182588552976226706136826653819538066762792132573421707938544421932478022107752281419450323217318012421985184742583303585403541039172516873941777433343069971 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082P01AtanShifted.hi) = N3.frac (562195008730663182588552976226706136826653819538066762792132573421707938544421932478022107752281419450323217318012421985184742583303585403541039172516873941777433343069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (34269547734815355568193503315767563052526052648586042366089776447428730109146976568823047051877625820851678349753495705000480370049108392632023729720996995 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (562195008730990587093711857800403375708566283831059251264673912546554043064379484990834621425366568805818686721155729448046922225524676207218994749632495200117425817743597 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082P01AtanShifted.lo) = N3.frac (562195008730990587093711857800403375708566283831059251264673912546554043064379484990834621425366568805818686721155729448046922225524676207218994749632495200117425817743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G010082P01AtanPositive.lo = N3.frac (562195008730663182588552976226706136826653819538066762792132573421707938544421932478022107752281419450323217318012421985184742583303585403541039172516873941777433343069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1594c4565c5617b7
  have hBridge46 : q11EdgeS000G010082P01AtanPositive.hi = N3.frac (562195008730990587093711857800403375708566283831059251264673912546554043064379484990834621425366568805818686721155729448046922225524676207218994749632495200117425817743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e208dcc28a8332f
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (562195008730663182588552976226706136826653819538066762792132573421707938544421932478022107752281419450323217318012421985184742583303585403541039172516873941777433343069971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (562195008730663182588552976226706136826653819538066762792132573421707938544421932478022107752281419450323217318012421985184742583303585403541039172516873941777433343069971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082P01AtanShifted.hi) = q11EdgeS000G010082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (562195008730990587093711857800403375708566283831059251264673912546554043064379484990834621425366568805818686721155729448046922225524676207218994749632495200117425817743597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (562195008730990587093711857800403375708566283831059251264673912546554043064379484990834621425366568805818686721155729448046922225524676207218994749632495200117425817743597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082P01AtanShifted.lo) = q11EdgeS000G010082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G010082P01AtanValue_exact : atanI q11EdgeS000G010082P01AtanArgument = q11EdgeS000G010082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G010082P01AtanArgument q11EdgeS000G010082P01AtanMagnitude q11EdgeS000G010082P01AtanPositive q11EdgeS000G010082P01AtanValue
    q11EdgeS000G010082P01AtanMagnitude_exact q11EdgeS000G010082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P01AtanArgument = N3.frac (5078414838770018910023) (46106705425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46106705425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46106705424999999999 rfl
  have hInt7 : (0 : Int) * 46106705425000000000 ≤ (5078414838770018910023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078414838770018910023 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G010082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082P01AtanPositive.lo = N3.frac (562195008730663182588552976226706136826653819538066762792132573421707938544421932478022107752281419450323217318012421985184742583303585403541039172516873941777433343069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1594c4565c5617b7
  have hBridge10 : q11EdgeS000G010082P01AtanPositive.hi = N3.frac (562195008730990587093711857800403375708566283831059251264673912546554043064379484990834621425366568805818686721155729448046922225524676207218994749632495200117425817743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e208dcc28a8332f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1717126682629 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (562195008730663182588552976226706136826653819538066762792132573421707938544421932478022107752281419450323217318012421985184742583303585403541039172516873941777433343069971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 113872075305559229831892800771131709506849732739809111158984695709109903628996395623750480439017142485753757152719774610354374577962435389298488978402385742201263275114496 rfl
  have hInt13 : (562195008730663182588552976226706136826653819538066762792132573421707938544421932478022107752281419450323217318012421985184742583303585403541039172516873941777433343069971 : Int) * 1099511627776 < ((1717126682629 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 246112983123839477528322360101913221673811011801230570096569160921481763507352640813546641896970046866935917374931454390158787827089829088453423925072814257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G010082P01AtanPositive.lo) = N3.frac (1717126682629) 1099511627776 := root129_rdn_cert (1717126682629 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1717126682631 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (562195008730990587093711857800403375708566283831059251264673912546554043064379484990834621425366568805818686721155729448046922225524676207218994749632495200117425817743597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 113872077284598191071141269546378637057836978783613090513806505309677878280133363782562645815930807576365242117112351975682057803163155193760800789841727210190240871350271 rfl
  have hInt17 : (562195008730990587093711857800403375708566283831059251264673912546554043064379484990834621425366568805818686721155729448046922225524676207218994749632495200117425817743597 : Int) * 1099511627776 ≤ (1717126682631 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 246112981144800516289073891326666294122823765757426590741747351320913788856215672654734476520056381776324432410538877024831104601889109283991112113633472789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G010082P01AtanPositive.hi) = N3.frac (1717126682631) 1099511627776 := root129_rup_cert (1717126682631 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G010082P01AtanValue.lo = N3.frac (1717126682629) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G010082P01AtanValue.hi = N3.frac (1717126682631) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717126682629 : Int) * 1099511627776 = (1717126682629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G010082P01AtanPositive.lo) = q11EdgeS000G010082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717126682631 : Int) * 1099511627776 = (1717126682631 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G010082P01AtanPositive.hi) = q11EdgeS000G010082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G010082P01 : EV := ⟨⟨((-618946991687 : Rat) / 1099511627776), ((-154736747921 : Rat) / 274877906944)⟩, ⟨((389603586539 : Rat) / 549755813888), ((779207173079 : Rat) / 1099511627776)⟩, ⟨((1717126682629 : Rat) / 1099511627776), ((1717126682631 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G010082P01AtU_exact : edge q11EdgeS000G010082P01U q11EdgeS000G010082Y = q11EdgeS000G010082P01 := by
  refine q11Edge082_exact q11EdgeS000G010082P01U q11EdgeS000G010082Y q11EdgeS000G010082P01LogArgument q11EdgeS000G010082P01AtanArgument q11EdgeS000G010082P01LogValue q11EdgeS000G010082P01AtanValue q11EdgeS000G010082P01
    q11EdgeS000G010082P01LogArgument_exact q11EdgeS000G010082P01AtanArgument_exact q11EdgeS000G010082P01LogValue_exact q11EdgeS000G010082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P01U = N3.frac (5078414838770018910023) (2500162150095165822500) := rfl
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
  have hInt17 : 0 < (2500162150095165822500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500162150095165822499 rfl
  have hInt18 : (0 : Int) * 2500162150095165822500 ≤ (5078414838770018910023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078414838770018910023 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G010082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000064860038066329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000064860038066328 rfl
  have hInt22 : (0 : Int) * 1000064860038066329 ≤ (18442682170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18442682170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G010082P01LogValue.lo = N3.frac (389603586539) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G010082P01LogValue.hi = N3.frac (779207173079) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (389603586539 : Int) * (549755813888 : Int) = (389603586539 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P01LogValue.lo) = N3.frac (389603586539) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (779207173079 : Int) * (1099511627776 : Int) = (779207173079 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P01LogValue.hi) = N3.frac (779207173079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G010082P01AtanValue.lo = N3.frac (1717126682629) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G010082P01AtanValue.hi = N3.frac (1717126682631) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((389603586539 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160152227349 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P01LogValue.lo) - (1 : Rat)) = N3.frac (-160152227349) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500162150095165822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374478677677539903402808442880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5078414838770018910023 : Int) * (-160152227349 : Int) * (1374478677677539903402808442880000 : Int) = (-813319447831231248003032670819027 : Int) * 2500162150095165822500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P01LogValue.lo) - (1 : Rat))) = N3.frac (-813319447831231248003032670819027) (1374478677677539903402808442880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18442682170000000 : Int) * (1717126682629 : Int) * (8590491735484624396267552768 : Int) = (247409544166821148632265625 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G010082Y * q11EdgeS000G010082P01AtanValue.lo) = N3.frac (247409544166821148632265625) (8590491735484624396267552768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374478677677539903402808442880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374478677677539903402808442880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-813319447831231248003032670819027 : Int) * 8590491735484624396267552768 + (247409544166821148632265625 : Int) * 1374478677677539903402808442880000) * (1374478677677539903402808442880000 : Int) = (-773733920764539864221870170819027 : Int) * 1374478677677539903402808442880000 * 8590491735484624396267552768 := rfl
  have hBridge57 : ((q11EdgeS000G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P01AtanValue.lo)) = N3.frac (-773733920764539864221870170819027) (1374478677677539903402808442880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((779207173079 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320304454697 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P01LogValue.hi) - (1 : Rat)) = N3.frac (-320304454697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500162150095165822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748957355355079806805616885760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5078414838770018910023 : Int) * (-320304454697 : Int) * (2748957355355079806805616885760000 : Int) = (-1626638895657384081167295322728031 : Int) * 2500162150095165822500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1626638895657384081167295322728031) (2748957355355079806805616885760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18442682170000000 : Int) * (1717126682631 : Int) * (8590491735484624396267552768 : Int) = (247409544167109315541171875 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G010082Y * q11EdgeS000G010082P01AtanValue.hi) = N3.frac (247409544167109315541171875) (8590491735484624396267552768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748957355355079806805616885760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748957355355079806805616885760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1626638895657384081167295322728031 : Int) * 8590491735484624396267552768 + (247409544167109315541171875 : Int) * 2748957355355079806805616885760000) * (2748957355355079806805616885760000 : Int) = (-1547467841523909100194120322728031 : Int) * 2748957355355079806805616885760000 * 8590491735484624396267552768 := rfl
  have hBridge77 : ((q11EdgeS000G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P01AtanValue.hi)) = N3.frac (-1547467841523909100194120322728031) (2748957355355079806805616885760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374478677677539903402808442880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-618946991687 : Int) * 1374478677677539903402808442880000 ≤ (-773733920764539864221870170819027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1113210527838365171533222456066048 rfl
  have hInt80 : (-773733920764539864221870170819027 : Int) * 1099511627776 < ((-618946991687 : Int)+1) * 1374478677677539903402808442880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261268149839174731869585986813951 rfl
  have hBridge81 : (rdn ((q11EdgeS000G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P01AtanValue.lo))) = N3.frac (-618946991687) 1099511627776 := root129_rdn_cert (-618946991687 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748957355355079806805616885760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-618946991684 : Int)-1) * 2748957355355079806805616885760000 < (-1547467841523909100194120322728031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2413672228330847374690501152210943 rfl
  have hInt84 : (-1547467841523909100194120322728031 : Int) * 1099511627776 ≤ (-618946991684 : Int) * 2748957355355079806805616885760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 335285127024232432115115733549056 rfl
  have hBridge85 : (rup ((q11EdgeS000G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P01AtanValue.hi))) = N3.frac (-618946991684) 1099511627776 := root129_rup_cert (-618946991684 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G010082P01.g.lo = N3.frac (-618946991687) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-618946991687 : Int) * 1099511627776 = (-618946991687 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P01AtanValue.lo))) = q11EdgeS000G010082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G010082P01.g.hi = N3.frac (-154736747921) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-618946991684 : Int) * 274877906944 = (-154736747921 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P01AtanValue.hi))) = q11EdgeS000G010082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G010082P01.l.lo = N3.frac (389603586539) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (389603586539 : Int) * 549755813888 = (389603586539 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P01LogValue.lo) = q11EdgeS000G010082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G010082P01.l.hi = N3.frac (779207173079) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (779207173079 : Int) * 1099511627776 = (779207173079 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P01LogValue.hi) = q11EdgeS000G010082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G010082P01.a.lo = N3.frac (1717126682629) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1717126682629 : Int) * 1099511627776 = (1717126682629 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G010082P01AtanValue.lo = q11EdgeS000G010082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G010082P01.a.hi = N3.frac (1717126682631) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1717126682631 : Int) * 1099511627776 = (1717126682631 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G010082P01AtanValue.hi = q11EdgeS000G010082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G010082P01_exact : edge (q11EdgeS000G010082X - pinnedEdge 1) q11EdgeS000G010082Y = q11EdgeS000G010082P01 := by
  rw [q11EdgeS000G010082P01U_exact]
  exact q11EdgeS000G010082P01AtU_exact

end Li2Lean.P0.Q11Data
end
