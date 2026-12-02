/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G008.Coordinates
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
def q11EdgeS000G008082P01U : Rat := ((5078444192216909314127 : Rat) / 2500106260059197802500)
def q11EdgeS000G008082P01LogArgument : Rat := ((25791988509402754547310608051323045561772129 : Rat) / 6250531311587189193220491679820829006250000)
def q11EdgeS000G008082P01AtanArgument : Rat := ((5078444192216909314127 : Rat) / 37324200475000000000)
theorem q11EdgeS000G008082P01U_exact : q11EdgeS000G008082X - pinnedEdge 1 = q11EdgeS000G008082P01U := by
  have hBridge1 : q11EdgeS000G008082X = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500106260059197802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031968079478216980129 : Int) * 32 - (12 : Int) * 5000212520118395605000) * (2500106260059197802500 : Int) = (5078444192216909314127 : Int) * 5000212520118395605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G008082X - pinnedEdge 1) = N3.frac (5078444192216909314127) (2500106260059197802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G008082P01U = N3.frac (5078444192216909314127) (2500106260059197802500) := rfl
  have hInt9 : (2500106260059197802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500106260059197802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5078444192216909314127 : Int) * 2500106260059197802500 = (5078444192216909314127 : Int) * 2500106260059197802500 := rfl
  have hBridge12 : (q11EdgeS000G008082X - pinnedEdge 1) = q11EdgeS000G008082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G008082P01LogArgument_exact : q11EdgeS000G008082P01U ^ 2 + q11EdgeS000G008082Y ^ 2 = q11EdgeS000G008082P01LogArgument := by
  have hBridge1 : q11EdgeS000G008082P01U = N3.frac (5078444192216909314127) (2500106260059197802500) := rfl
  have hInt2 : (2500106260059197802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500106260059197802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6250531311587189193220491679820829006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5078444192216909314127 : Int) * (5078444192216909314127 : Int) * (6250531311587189193220491679820829006250000 : Int) = (25790595413461656557084983051323045561772129 : Int) * 2500106260059197802500 * 2500106260059197802500 := rfl
  have hBridge6 : (q11EdgeS000G008082P01U * q11EdgeS000G008082P01U) = N3.frac (25790595413461656557084983051323045561772129) (6250531311587189193220491679820829006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P01U ^ 2) = (q11EdgeS000G008082P01U * q11EdgeS000G008082P01U) := pow_two q11EdgeS000G008082P01U
  have hBridge8 : (q11EdgeS000G008082P01U ^ 2) = N3.frac (25790595413461656557084983051323045561772129) (6250531311587189193220491679820829006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt10 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14929680190000000 : Int) * (14929680190000000 : Int) * (1000085009853950270915278668771332641 : Int) = (222895350575678436100000000000000 : Int) * 1000042504023679121 * 1000042504023679121 := rfl
  have hBridge14 : (q11EdgeS000G008082Y * q11EdgeS000G008082Y) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G008082Y ^ 2) = (q11EdgeS000G008082Y * q11EdgeS000G008082Y) := pow_two q11EdgeS000G008082Y
  have hBridge16 : (q11EdgeS000G008082Y ^ 2) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := hBridge15.trans hBridge14
  have hInt17 : (6250531311587189193220491679820829006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250531311587189193220491679820829006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25790595413461656557084983051323045561772129 : Int) * 1000085009853950270915278668771332641 + (222895350575678436100000000000000 : Int) * 6250531311587189193220491679820829006250000) * (6250531311587189193220491679820829006250000 : Int) = (25791988509402754547310608051323045561772129 : Int) * 6250531311587189193220491679820829006250000 * 1000085009853950270915278668771332641 := rfl
  have hBridge21 : ((q11EdgeS000G008082P01U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = N3.frac (25791988509402754547310608051323045561772129) (6250531311587189193220491679820829006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G008082P01LogArgument = N3.frac (25791988509402754547310608051323045561772129) (6250531311587189193220491679820829006250000) := rfl
  have hInt23 : (6250531311587189193220491679820829006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6250531311587189193220491679820829006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25791988509402754547310608051323045561772129 : Int) * 6250531311587189193220491679820829006250000 = (25791988509402754547310608051323045561772129 : Int) * 6250531311587189193220491679820829006250000 := rfl
  have hBridge26 : ((q11EdgeS000G008082P01U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = q11EdgeS000G008082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G008082P01AtanArgument_exact : q11EdgeS000G008082P01U / q11EdgeS000G008082Y = q11EdgeS000G008082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G008082P01U = N3.frac (5078444192216909314127) (2500106260059197802500) := rfl
  have hBridge2 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt3 : (2500106260059197802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37324200475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14929680190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5078444192216909314127 : Int) * 1000042504023679121 * (37324200475000000000 : Int) = (5078444192216909314127 : Int) * 2500106260059197802500 * (14929680190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G008082P01U / q11EdgeS000G008082Y) = N3.frac (5078444192216909314127) (37324200475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G008082P01AtanArgument = N3.frac (5078444192216909314127) (37324200475000000000) := rfl
  have hInt10 : (37324200475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37324200475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5078444192216909314127 : Int) * 37324200475000000000 = (5078444192216909314127 : Int) * 37324200475000000000 := rfl
  have hBridge13 : (q11EdgeS000G008082P01U / q11EdgeS000G008082Y) = q11EdgeS000G008082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G008082P01LogK : Int := 2
def q11EdgeS000G008082P01LogDown : Rat := ((567123614295 : Rat) / 549755813888)
def q11EdgeS000G008082P01LogUp : Rat := ((1134247228591 : Rat) / 1099511627776)
def q11EdgeS000G008082P01LogY : Rat := ((17367800407 : Rat) / 1116879428183)
theorem q11EdgeS000G008082P01LogK_exact : logRed q11EdgeS000G008082P01LogArgument = q11EdgeS000G008082P01LogK := by
  have hBridge1 : q11EdgeS000G008082P01LogArgument = N3.frac (25791988509402754547310608051323045561772129) (6250531311587189193220491679820829006250000) := rfl
  have hInt2 : (6250531311587189193220491679820829006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-403687137384490007062240175818261382766031 : Int) * 25791988509402754547310608051323045561772129 + (1665761435273984550074465456319555131821623 : Int) * 6250531311587189193220491679820829006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G008082P01LogArgument.num = (25791988509402754547310608051323045561772129 : Int) ∧ q11EdgeS000G008082P01LogArgument.den = (6250531311587189193220491679820829006250000 : Nat) := N3.canonical hInt2 (-403687137384490007062240175818261382766031) (1665761435273984550074465456319555131821623) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25791988509402754547310608051323045561772129 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25791988509402754547310608051323045561772129 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25791988509402754547310608051323045561772129 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6250531311587189193220491679820829006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6250531311587189193220491679820829006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6250531311587189193220491679820829006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6250531311587189193220491679820829006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25791988509402754547310608051323045561772129 : Int) * 1 * (25002125246348756772881966719283316025000000 : Int) = (25791988509402754547310608051323045561772129 : Int) * 6250531311587189193220491679820829006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G008082P01LogArgument / pow2z (2 : Int)) = N3.frac (25791988509402754547310608051323045561772129) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25002125246348756772881966719283316025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25002125246348756772881966719283316024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25791988509402754547310608051323045561772129 : Int) * 3 ≤ (4 : Int) * 25002125246348756772881966719283316025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22632535457186763449596042723164127414683613 rfl
  have hBridge42 : (q11EdgeS000G008082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25002125246348756772881966719283316025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25002125246348756772881966719283316024999999 rfl
  have hInt45 : (2 : Int) * 25002125246348756772881966719283316025000000 ≤ (25791988509402754547310608051323045561772129 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27371715035510750096167890715402504635316387 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G008082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G008082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G008082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25791988509402754547310608051323045561772129 : Int) - (Nat.log2 6250531311587189193220491679820829006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G008082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G008082P01LogDown_exact : rdn (q11EdgeS000G008082P01LogArgument / pow2z q11EdgeS000G008082P01LogK) = q11EdgeS000G008082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G008082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G008082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P01LogArgument = N3.frac (25791988509402754547310608051323045561772129) (6250531311587189193220491679820829006250000) := rfl
  have hInt10 : (6250531311587189193220491679820829006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25791988509402754547310608051323045561772129 : Int) * 1 * (25002125246348756772881966719283316025000000 : Int) = (25791988509402754547310608051323045561772129 : Int) * 6250531311587189193220491679820829006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P01LogArgument / pow2z q11EdgeS000G008082P01LogK) = N3.frac (25791988509402754547310608051323045561772129) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25002125246348756772881966719283316025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134247228590 : Int) * 25002125246348756772881966719283316025000000 ≤ (25791988509402754547310608051323045561772129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22162147658309843046817463664500761229055104 rfl
  have hInt18 : (25791988509402754547310608051323045561772129 : Int) * 1099511627776 < ((1134247228590 : Int)+1) * 25002125246348756772881966719283316025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2839977588038913726064503054782554795944895 rfl
  have hBridge19 : (rdn (q11EdgeS000G008082P01LogArgument / pow2z q11EdgeS000G008082P01LogK)) = N3.frac (1134247228590) 1099511627776 := root129_rdn_cert (1134247228590 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082P01LogDown = N3.frac (567123614295) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134247228590 : Int) * 549755813888 = (567123614295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G008082P01LogArgument / pow2z q11EdgeS000G008082P01LogK)) = q11EdgeS000G008082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082P01LogUp_exact : rup (q11EdgeS000G008082P01LogArgument / pow2z q11EdgeS000G008082P01LogK) = q11EdgeS000G008082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G008082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G008082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P01LogArgument = N3.frac (25791988509402754547310608051323045561772129) (6250531311587189193220491679820829006250000) := rfl
  have hInt10 : (6250531311587189193220491679820829006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25002125246348756772881966719283316025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25791988509402754547310608051323045561772129 : Int) * 1 * (25002125246348756772881966719283316025000000 : Int) = (25791988509402754547310608051323045561772129 : Int) * 6250531311587189193220491679820829006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P01LogArgument / pow2z q11EdgeS000G008082P01LogK) = N3.frac (25791988509402754547310608051323045561772129) (25002125246348756772881966719283316025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25002125246348756772881966719283316025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134247228591 : Int)-1) * 25002125246348756772881966719283316025000000 < (25791988509402754547310608051323045561772129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22162147658309843046817463664500761229055103 rfl
  have hInt18 : (25791988509402754547310608051323045561772129 : Int) * 1099511627776 ≤ (1134247228591 : Int) * 25002125246348756772881966719283316025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2839977588038913726064503054782554795944896 rfl
  have hBridge19 : (rup (q11EdgeS000G008082P01LogArgument / pow2z q11EdgeS000G008082P01LogK)) = N3.frac (1134247228591) 1099511627776 := root129_rup_cert (1134247228591 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082P01LogUp = N3.frac (1134247228591) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134247228591 : Int) * 1099511627776 = (1134247228591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G008082P01LogArgument / pow2z q11EdgeS000G008082P01LogK)) = q11EdgeS000G008082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082P01LogY_exact : logCoordinate q11EdgeS000G008082P01LogDown = q11EdgeS000G008082P01LogY := by
  have hBridge1 : q11EdgeS000G008082P01LogDown = N3.frac (567123614295) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((567123614295 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (17367800407 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G008082P01LogDown - (1 : Rat)) = N3.frac (17367800407) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((567123614295 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1116879428183 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G008082P01LogDown + (1 : Rat)) = N3.frac (1116879428183) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17367800407 : Int) * 549755813888 * (1116879428183 : Int) = (17367800407 : Int) * 549755813888 * (1116879428183 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G008082P01LogDown - (1 : Rat)) / (q11EdgeS000G008082P01LogDown + (1 : Rat))) = N3.frac (17367800407) (1116879428183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G008082P01LogDown = ((q11EdgeS000G008082P01LogDown - (1 : Rat)) / (q11EdgeS000G008082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G008082P01LogDown = N3.frac (17367800407) (1116879428183) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G008082P01LogY = N3.frac (17367800407) (1116879428183) := rfl
  have hInt23 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17367800407 : Int) * 1116879428183 = (17367800407 : Int) * 1116879428183 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G008082P01LogDown = q11EdgeS000G008082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G008082P01LogH0 : Rat := ((10466492480864664772517385632261149093513068670777907094407077246014695275389901429998200278877073330410359099780095265918252 : Rat) / 10465648786838825705544352598788406236095988928969381297069425368038892685770253154929373549373578765795806188326790258445785)
def q11EdgeS000G008082P01LogH1 : Rat := ((2797018474228346667910716721815228241327346597092161471305166913677119453669274121651639752644536483 : Rat) / 8389837956524514700206344662829757064483993352243649802333650988355424358300932145597631224007941065)
def q11EdgeS000G008082P01LogH2 : Rat := ((1345383214943959484991373098449564724387772519825409902935486426407199160672 : Rat) / 6725754166837536863288166949179488504887785742155019845453523318058411430585)
def q11EdgeS000G008082P01LogH3 : Rat := ((154078502988202202072259004482636069154251684895439 : Rat) / 1078346670034408618077995000100555327352500805184853)
def q11EdgeS000G008082P01LogH4 : Rat := ((13724330992501032105787220 : Rat) / 123494546052740120413467411)
def q11EdgeS000G008082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082P01LogP1 : Rat := ((301640490977389365649 : Rat) / 1247419657098385054681489)
def q11EdgeS000G008082P01LogP2 : Rat := ((90986985797080515305597028103754621191201 : Rat) / 1556055800915452551339098124243225580595239257121)
def q11EdgeS000G008082P01LogP3 : Rat := ((27445359068384119536755884790475829453426607889710238130454449 : Rat) / 1941054593603906742651707633240833623344238309424248151646038475630133169)
def q11EdgeS000G008082P01LogP4 : Rat := ((8278631584438131415142602304077898504218932409241804862388712119785615616199822401 : Rat) / 2421309655562630505110056179748847637657718139175656508610000285239660709466358483577959949208641)
def q11EdgeS000G008082P01LogP5 : Rat := ((2497170495750840807503769022810313041840648864120126844860168613783018867037507315943109154539850103249 : Rat) / 3020389260270945369565469725480059519796822201722765165099401260617285046398341458854076060425275257083926749877861546449)
def q11EdgeS000G008082P01LogP6 : Rat := ((753247734392534425846745711691815727375392300510881868990698415575426602265003043741652208918718190399047752916087263893601 : Rat) / 3767692935350827562500235555410754990961059890089101234771553200652050338841373716292737471272364509100272136021993267658547206492422360673982561)
theorem q11EdgeS000G008082P01LogH6_exact : hsum (q11EdgeS000G008082P01LogY ^ 2) 6 0 = q11EdgeS000G008082P01LogH6 := by
  have hBridge1 : q11EdgeS000G008082P01LogY = N3.frac (17367800407) (1116879428183) := rfl
  have hInt2 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17367800407 : Int) * (17367800407 : Int) * (1247419657098385054681489 : Int) = (301640490977389365649 : Int) * 1116879428183 * 1116879428183 := rfl
  have hBridge6 : (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) = N3.frac (301640490977389365649) (1247419657098385054681489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P01LogY ^ 2) = (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) := pow_two q11EdgeS000G008082P01LogY
  have hBridge8 : (q11EdgeS000G008082P01LogY ^ 2) = N3.frac (301640490977389365649) (1247419657098385054681489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G008082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G008082P01LogH5_exact : hsum (q11EdgeS000G008082P01LogY ^ 2) 5 1 = q11EdgeS000G008082P01LogH5 := by
  have hBridge1 : q11EdgeS000G008082P01LogY = N3.frac (17367800407) (1116879428183) := rfl
  have hInt2 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17367800407 : Int) * (17367800407 : Int) * (1247419657098385054681489 : Int) = (301640490977389365649 : Int) * 1116879428183 * 1116879428183 := rfl
  have hBridge6 : (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) = N3.frac (301640490977389365649) (1247419657098385054681489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P01LogY ^ 2) = (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) := pow_two q11EdgeS000G008082P01LogY
  have hBridge8 : (q11EdgeS000G008082P01LogY ^ 2) = N3.frac (301640490977389365649) (1247419657098385054681489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301640490977389365649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1247419657098385054681489 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G008082P01LogY ^ 2) * q11EdgeS000G008082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082P01LogY ^ 2) * q11EdgeS000G008082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082P01LogY ^ 2) * q11EdgeS000G008082P01LogH6)) = q11EdgeS000G008082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P01LogY ^ 2) 5 0 q11EdgeS000G008082P01LogH6 q11EdgeS000G008082P01LogH5 q11EdgeS000G008082P01LogH6_exact hBridge32
theorem q11EdgeS000G008082P01LogH4_exact : hsum (q11EdgeS000G008082P01LogY ^ 2) 4 2 = q11EdgeS000G008082P01LogH4 := by
  have hBridge1 : q11EdgeS000G008082P01LogY = N3.frac (17367800407) (1116879428183) := rfl
  have hInt2 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17367800407 : Int) * (17367800407 : Int) * (1247419657098385054681489 : Int) = (301640490977389365649 : Int) * 1116879428183 * 1116879428183 := rfl
  have hBridge6 : (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) = N3.frac (301640490977389365649) (1247419657098385054681489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P01LogY ^ 2) = (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) := pow_two q11EdgeS000G008082P01LogY
  have hBridge8 : (q11EdgeS000G008082P01LogY ^ 2) = N3.frac (301640490977389365649) (1247419657098385054681489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P01LogH4 = N3.frac (13724330992501032105787220) (123494546052740120413467411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13721616228082235601496379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301640490977389365649 : Int) * (1 : Int) * (13721616228082235601496379 : Int) = (301640490977389365649 : Int) * 1247419657098385054681489 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G008082P01LogY ^ 2) * q11EdgeS000G008082P01LogH5) = N3.frac (301640490977389365649) (13721616228082235601496379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13721616228082235601496379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123494546052740120413467411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13721616228082235601496379 + (301640490977389365649 : Int) * 9) * (123494546052740120413467411 : Int) = (13724330992501032105787220 : Int) * 9 * 13721616228082235601496379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082P01LogY ^ 2) * q11EdgeS000G008082P01LogH5)) = N3.frac (13724330992501032105787220) (123494546052740120413467411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123494546052740120413467411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123494546052740120413467411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13724330992501032105787220 : Int) * 123494546052740120413467411 = (13724330992501032105787220 : Int) * 123494546052740120413467411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082P01LogY ^ 2) * q11EdgeS000G008082P01LogH5)) = q11EdgeS000G008082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P01LogY ^ 2) 4 1 q11EdgeS000G008082P01LogH5 q11EdgeS000G008082P01LogH4 q11EdgeS000G008082P01LogH5_exact hBridge32
theorem q11EdgeS000G008082P01LogH3_exact : hsum (q11EdgeS000G008082P01LogY ^ 2) 3 3 = q11EdgeS000G008082P01LogH3 := by
  have hBridge1 : q11EdgeS000G008082P01LogY = N3.frac (17367800407) (1116879428183) := rfl
  have hInt2 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17367800407 : Int) * (17367800407 : Int) * (1247419657098385054681489 : Int) = (301640490977389365649 : Int) * 1116879428183 * 1116879428183 := rfl
  have hBridge6 : (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) = N3.frac (301640490977389365649) (1247419657098385054681489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P01LogY ^ 2) = (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) := pow_two q11EdgeS000G008082P01LogY
  have hBridge8 : (q11EdgeS000G008082P01LogY ^ 2) = N3.frac (301640490977389365649) (1247419657098385054681489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P01LogH3 = N3.frac (154078502988202202072259004482636069154251684895439) (1078346670034408618077995000100555327352500805184853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P01LogH4 = N3.frac (13724330992501032105787220) (123494546052740120413467411) := rfl
  have hInt19 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123494546052740120413467411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (154049524290629802582570714300079332478928686454979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301640490977389365649 : Int) * (13724330992501032105787220 : Int) * (154049524290629802582570714300079332478928686454979 : Int) = (4139813938914212812612883222390953617571205780 : Int) * 1247419657098385054681489 * 123494546052740120413467411 := rfl
  have hBridge23 : ((q11EdgeS000G008082P01LogY ^ 2) * q11EdgeS000G008082P01LogH4) = N3.frac (4139813938914212812612883222390953617571205780) (154049524290629802582570714300079332478928686454979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (154049524290629802582570714300079332478928686454979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1078346670034408618077995000100555327352500805184853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 154049524290629802582570714300079332478928686454979 + (4139813938914212812612883222390953617571205780 : Int) * 7) * (1078346670034408618077995000100555327352500805184853 : Int) = (154078502988202202072259004482636069154251684895439 : Int) * 7 * 154049524290629802582570714300079332478928686454979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082P01LogY ^ 2) * q11EdgeS000G008082P01LogH4)) = N3.frac (154078502988202202072259004482636069154251684895439) (1078346670034408618077995000100555327352500805184853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1078346670034408618077995000100555327352500805184853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1078346670034408618077995000100555327352500805184853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154078502988202202072259004482636069154251684895439 : Int) * 1078346670034408618077995000100555327352500805184853 = (154078502988202202072259004482636069154251684895439 : Int) * 1078346670034408618077995000100555327352500805184853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082P01LogY ^ 2) * q11EdgeS000G008082P01LogH4)) = q11EdgeS000G008082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P01LogY ^ 2) 3 2 q11EdgeS000G008082P01LogH4 q11EdgeS000G008082P01LogH3 q11EdgeS000G008082P01LogH4_exact hBridge32
theorem q11EdgeS000G008082P01LogH2_exact : hsum (q11EdgeS000G008082P01LogY ^ 2) 2 4 = q11EdgeS000G008082P01LogH2 := by
  have hBridge1 : q11EdgeS000G008082P01LogY = N3.frac (17367800407) (1116879428183) := rfl
  have hInt2 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17367800407 : Int) * (17367800407 : Int) * (1247419657098385054681489 : Int) = (301640490977389365649 : Int) * 1116879428183 * 1116879428183 := rfl
  have hBridge6 : (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) = N3.frac (301640490977389365649) (1247419657098385054681489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P01LogY ^ 2) = (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) := pow_two q11EdgeS000G008082P01LogY
  have hBridge8 : (q11EdgeS000G008082P01LogY ^ 2) = N3.frac (301640490977389365649) (1247419657098385054681489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P01LogH2 = N3.frac (1345383214943959484991373098449564724387772519825409902935486426407199160672) (6725754166837536863288166949179488504887785742155019845453523318058411430585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P01LogH3 = N3.frac (154078502988202202072259004482636069154251684895439) (1078346670034408618077995000100555327352500805184853) := rfl
  have hInt19 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1078346670034408618077995000100555327352500805184853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1345150833367507372657633389835897700977557148431003969090704663611682286117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301640490977389365649 : Int) * (154078502988202202072259004482636069154251684895439 : Int) * (1345150833367507372657633389835897700977557148431003969090704663611682286117 : Int) = (46476315290422466747941722733404682043074278881186768956352559103374911 : Int) * 1247419657098385054681489 * 1078346670034408618077995000100555327352500805184853 := rfl
  have hBridge23 : ((q11EdgeS000G008082P01LogY ^ 2) * q11EdgeS000G008082P01LogH3) = N3.frac (46476315290422466747941722733404682043074278881186768956352559103374911) (1345150833367507372657633389835897700977557148431003969090704663611682286117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1345150833367507372657633389835897700977557148431003969090704663611682286117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6725754166837536863288166949179488504887785742155019845453523318058411430585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1345150833367507372657633389835897700977557148431003969090704663611682286117 + (46476315290422466747941722733404682043074278881186768956352559103374911 : Int) * 5) * (6725754166837536863288166949179488504887785742155019845453523318058411430585 : Int) = (1345383214943959484991373098449564724387772519825409902935486426407199160672 : Int) * 5 * 1345150833367507372657633389835897700977557148431003969090704663611682286117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082P01LogY ^ 2) * q11EdgeS000G008082P01LogH3)) = N3.frac (1345383214943959484991373098449564724387772519825409902935486426407199160672) (6725754166837536863288166949179488504887785742155019845453523318058411430585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6725754166837536863288166949179488504887785742155019845453523318058411430585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6725754166837536863288166949179488504887785742155019845453523318058411430585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1345383214943959484991373098449564724387772519825409902935486426407199160672 : Int) * 6725754166837536863288166949179488504887785742155019845453523318058411430585 = (1345383214943959484991373098449564724387772519825409902935486426407199160672 : Int) * 6725754166837536863288166949179488504887785742155019845453523318058411430585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082P01LogY ^ 2) * q11EdgeS000G008082P01LogH3)) = q11EdgeS000G008082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P01LogY ^ 2) 2 3 q11EdgeS000G008082P01LogH3 q11EdgeS000G008082P01LogH2 q11EdgeS000G008082P01LogH3_exact hBridge32
theorem q11EdgeS000G008082P01LogH1_exact : hsum (q11EdgeS000G008082P01LogY ^ 2) 1 5 = q11EdgeS000G008082P01LogH1 := by
  have hBridge1 : q11EdgeS000G008082P01LogY = N3.frac (17367800407) (1116879428183) := rfl
  have hInt2 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17367800407 : Int) * (17367800407 : Int) * (1247419657098385054681489 : Int) = (301640490977389365649 : Int) * 1116879428183 * 1116879428183 := rfl
  have hBridge6 : (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) = N3.frac (301640490977389365649) (1247419657098385054681489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P01LogY ^ 2) = (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) := pow_two q11EdgeS000G008082P01LogY
  have hBridge8 : (q11EdgeS000G008082P01LogY ^ 2) = N3.frac (301640490977389365649) (1247419657098385054681489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P01LogH1 = N3.frac (2797018474228346667910716721815228241327346597092161471305166913677119453669274121651639752644536483) (8389837956524514700206344662829757064483993352243649802333650988355424358300932145597631224007941065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P01LogH2 = N3.frac (1345383214943959484991373098449564724387772519825409902935486426407199160672) (6725754166837536863288166949179488504887785742155019845453523318058411430585) := rfl
  have hInt19 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6725754166837536863288166949179488504887785742155019845453523318058411430585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8389837956524514700206344662829757064483993352243649802333650988355424358300932145597631224007941065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301640490977389365649 : Int) * (1345383214943959484991373098449564724387772519825409902935486426407199160672 : Int) * (8389837956524514700206344662829757064483993352243649802333650988355424358300932145597631224007941065 : Int) = (405822053508434508601834205309219832682146344278203860616584225311334235630073119096011308556128 : Int) * 1247419657098385054681489 * 6725754166837536863288166949179488504887785742155019845453523318058411430585 := rfl
  have hBridge23 : ((q11EdgeS000G008082P01LogY ^ 2) * q11EdgeS000G008082P01LogH2) = N3.frac (405822053508434508601834205309219832682146344278203860616584225311334235630073119096011308556128) (8389837956524514700206344662829757064483993352243649802333650988355424358300932145597631224007941065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8389837956524514700206344662829757064483993352243649802333650988355424358300932145597631224007941065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8389837956524514700206344662829757064483993352243649802333650988355424358300932145597631224007941065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8389837956524514700206344662829757064483993352243649802333650988355424358300932145597631224007941065 + (405822053508434508601834205309219832682146344278203860616584225311334235630073119096011308556128 : Int) * 3) * (8389837956524514700206344662829757064483993352243649802333650988355424358300932145597631224007941065 : Int) = (2797018474228346667910716721815228241327346597092161471305166913677119453669274121651639752644536483 : Int) * 3 * 8389837956524514700206344662829757064483993352243649802333650988355424358300932145597631224007941065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082P01LogY ^ 2) * q11EdgeS000G008082P01LogH2)) = N3.frac (2797018474228346667910716721815228241327346597092161471305166913677119453669274121651639752644536483) (8389837956524514700206344662829757064483993352243649802333650988355424358300932145597631224007941065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8389837956524514700206344662829757064483993352243649802333650988355424358300932145597631224007941065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8389837956524514700206344662829757064483993352243649802333650988355424358300932145597631224007941065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2797018474228346667910716721815228241327346597092161471305166913677119453669274121651639752644536483 : Int) * 8389837956524514700206344662829757064483993352243649802333650988355424358300932145597631224007941065 = (2797018474228346667910716721815228241327346597092161471305166913677119453669274121651639752644536483 : Int) * 8389837956524514700206344662829757064483993352243649802333650988355424358300932145597631224007941065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082P01LogY ^ 2) * q11EdgeS000G008082P01LogH2)) = q11EdgeS000G008082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P01LogY ^ 2) 1 4 q11EdgeS000G008082P01LogH2 q11EdgeS000G008082P01LogH1 q11EdgeS000G008082P01LogH2_exact hBridge32
theorem q11EdgeS000G008082P01LogH0_exact : hsum (q11EdgeS000G008082P01LogY ^ 2) 0 6 = q11EdgeS000G008082P01LogH0 := by
  have hBridge1 : q11EdgeS000G008082P01LogY = N3.frac (17367800407) (1116879428183) := rfl
  have hInt2 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17367800407 : Int) * (17367800407 : Int) * (1247419657098385054681489 : Int) = (301640490977389365649 : Int) * 1116879428183 * 1116879428183 := rfl
  have hBridge6 : (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) = N3.frac (301640490977389365649) (1247419657098385054681489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P01LogY ^ 2) = (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) := pow_two q11EdgeS000G008082P01LogY
  have hBridge8 : (q11EdgeS000G008082P01LogY ^ 2) = N3.frac (301640490977389365649) (1247419657098385054681489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P01LogH0 = N3.frac (10466492480864664772517385632261149093513068670777907094407077246014695275389901429998200278877073330410359099780095265918252) (10465648786838825705544352598788406236095988928969381297069425368038892685770253154929373549373578765795806188326790258445785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P01LogH1 = N3.frac (2797018474228346667910716721815228241327346597092161471305166913677119453669274121651639752644536483) (8389837956524514700206344662829757064483993352243649802333650988355424358300932145597631224007941065) := rfl
  have hInt19 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8389837956524514700206344662829757064483993352243649802333650988355424358300932145597631224007941065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10465648786838825705544352598788406236095988928969381297069425368038892685770253154929373549373578765795806188326790258445785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301640490977389365649 : Int) * (2797018474228346667910716721815228241327346597092161471305166913677119453669274121651639752644536483 : Int) * (10465648786838825705544352598788406236095988928969381297069425368038892685770253154929373549373578765795806188326790258445785 : Int) = (843694025839066973033033472742857417079741808525797337651877975802589619648275068826729503494564614552911453305007472467 : Int) * 1247419657098385054681489 * 8389837956524514700206344662829757064483993352243649802333650988355424358300932145597631224007941065 := rfl
  have hBridge23 : ((q11EdgeS000G008082P01LogY ^ 2) * q11EdgeS000G008082P01LogH1) = N3.frac (843694025839066973033033472742857417079741808525797337651877975802589619648275068826729503494564614552911453305007472467) (10465648786838825705544352598788406236095988928969381297069425368038892685770253154929373549373578765795806188326790258445785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10465648786838825705544352598788406236095988928969381297069425368038892685770253154929373549373578765795806188326790258445785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10465648786838825705544352598788406236095988928969381297069425368038892685770253154929373549373578765795806188326790258445785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10465648786838825705544352598788406236095988928969381297069425368038892685770253154929373549373578765795806188326790258445785 + (843694025839066973033033472742857417079741808525797337651877975802589619648275068826729503494564614552911453305007472467 : Int) * 1) * (10465648786838825705544352598788406236095988928969381297069425368038892685770253154929373549373578765795806188326790258445785 : Int) = (10466492480864664772517385632261149093513068670777907094407077246014695275389901429998200278877073330410359099780095265918252 : Int) * 1 * 10465648786838825705544352598788406236095988928969381297069425368038892685770253154929373549373578765795806188326790258445785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082P01LogY ^ 2) * q11EdgeS000G008082P01LogH1)) = N3.frac (10466492480864664772517385632261149093513068670777907094407077246014695275389901429998200278877073330410359099780095265918252) (10465648786838825705544352598788406236095988928969381297069425368038892685770253154929373549373578765795806188326790258445785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10465648786838825705544352598788406236095988928969381297069425368038892685770253154929373549373578765795806188326790258445785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10465648786838825705544352598788406236095988928969381297069425368038892685770253154929373549373578765795806188326790258445785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10466492480864664772517385632261149093513068670777907094407077246014695275389901429998200278877073330410359099780095265918252 : Int) * 10465648786838825705544352598788406236095988928969381297069425368038892685770253154929373549373578765795806188326790258445785 = (10466492480864664772517385632261149093513068670777907094407077246014695275389901429998200278877073330410359099780095265918252 : Int) * 10465648786838825705544352598788406236095988928969381297069425368038892685770253154929373549373578765795806188326790258445785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082P01LogY ^ 2) * q11EdgeS000G008082P01LogH1)) = q11EdgeS000G008082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P01LogY ^ 2) 0 5 q11EdgeS000G008082P01LogH1 q11EdgeS000G008082P01LogH0 q11EdgeS000G008082P01LogH1_exact hBridge32
theorem q11EdgeS000G008082P01LogP0_exact : (q11EdgeS000G008082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G008082P01LogP0 := by
  have hBridge1 : q11EdgeS000G008082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G008082P01LogP1_exact : (q11EdgeS000G008082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G008082P01LogP1 := by
  have hBridge1 : q11EdgeS000G008082P01LogP1 = N3.frac (301640490977389365649) (1247419657098385054681489) := rfl
  have hBridge2 : q11EdgeS000G008082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082P01LogY = N3.frac (17367800407) (1116879428183) := rfl
  have hInt4 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17367800407 : Int) * (17367800407 : Int) * (1247419657098385054681489 : Int) = (301640490977389365649 : Int) * 1116879428183 * 1116879428183 := rfl
  have hBridge8 : (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) = N3.frac (301640490977389365649) (1247419657098385054681489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P01LogY ^ 2) = (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) := pow_two q11EdgeS000G008082P01LogY
  have hBridge10 : (q11EdgeS000G008082P01LogY ^ 2) = N3.frac (301640490977389365649) (1247419657098385054681489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (301640490977389365649 : Int) * (1247419657098385054681489 : Int) = (301640490977389365649 : Int) * 1 * 1247419657098385054681489 := rfl
  have hBridge15 : (q11EdgeS000G008082P01LogP0 * (q11EdgeS000G008082P01LogY ^ 2)) = N3.frac (301640490977389365649) (1247419657098385054681489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (301640490977389365649 : Int) * 1247419657098385054681489 = (301640490977389365649 : Int) * 1247419657098385054681489 := rfl
  have hBridge19 : (q11EdgeS000G008082P01LogP0 * (q11EdgeS000G008082P01LogY ^ 2)) = q11EdgeS000G008082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P01LogY ^ 2) 0 q11EdgeS000G008082P01LogP0 q11EdgeS000G008082P01LogP1 q11EdgeS000G008082P01LogP0_exact hBridge19
theorem q11EdgeS000G008082P01LogP2_exact : (q11EdgeS000G008082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G008082P01LogP2 := by
  have hBridge1 : q11EdgeS000G008082P01LogP2 = N3.frac (90986985797080515305597028103754621191201) (1556055800915452551339098124243225580595239257121) := rfl
  have hBridge2 : q11EdgeS000G008082P01LogP1 = N3.frac (301640490977389365649) (1247419657098385054681489) := rfl
  have hBridge3 : q11EdgeS000G008082P01LogY = N3.frac (17367800407) (1116879428183) := rfl
  have hInt4 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17367800407 : Int) * (17367800407 : Int) * (1247419657098385054681489 : Int) = (301640490977389365649 : Int) * 1116879428183 * 1116879428183 := rfl
  have hBridge8 : (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) = N3.frac (301640490977389365649) (1247419657098385054681489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P01LogY ^ 2) = (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) := pow_two q11EdgeS000G008082P01LogY
  have hBridge10 : (q11EdgeS000G008082P01LogY ^ 2) = N3.frac (301640490977389365649) (1247419657098385054681489) := hBridge9.trans hBridge8
  have hInt11 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1556055800915452551339098124243225580595239257121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (301640490977389365649 : Int) * (301640490977389365649 : Int) * (1556055800915452551339098124243225580595239257121 : Int) = (90986985797080515305597028103754621191201 : Int) * 1247419657098385054681489 * 1247419657098385054681489 := rfl
  have hBridge15 : (q11EdgeS000G008082P01LogP1 * (q11EdgeS000G008082P01LogY ^ 2)) = N3.frac (90986985797080515305597028103754621191201) (1556055800915452551339098124243225580595239257121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1556055800915452551339098124243225580595239257121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1556055800915452551339098124243225580595239257121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90986985797080515305597028103754621191201 : Int) * 1556055800915452551339098124243225580595239257121 = (90986985797080515305597028103754621191201 : Int) * 1556055800915452551339098124243225580595239257121 := rfl
  have hBridge19 : (q11EdgeS000G008082P01LogP1 * (q11EdgeS000G008082P01LogY ^ 2)) = q11EdgeS000G008082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P01LogY ^ 2) 1 q11EdgeS000G008082P01LogP1 q11EdgeS000G008082P01LogP2 q11EdgeS000G008082P01LogP1_exact hBridge19
theorem q11EdgeS000G008082P01LogP3_exact : (q11EdgeS000G008082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G008082P01LogP3 := by
  have hBridge1 : q11EdgeS000G008082P01LogP3 = N3.frac (27445359068384119536755884790475829453426607889710238130454449) (1941054593603906742651707633240833623344238309424248151646038475630133169) := rfl
  have hBridge2 : q11EdgeS000G008082P01LogP2 = N3.frac (90986985797080515305597028103754621191201) (1556055800915452551339098124243225580595239257121) := rfl
  have hBridge3 : q11EdgeS000G008082P01LogY = N3.frac (17367800407) (1116879428183) := rfl
  have hInt4 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17367800407 : Int) * (17367800407 : Int) * (1247419657098385054681489 : Int) = (301640490977389365649 : Int) * 1116879428183 * 1116879428183 := rfl
  have hBridge8 : (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) = N3.frac (301640490977389365649) (1247419657098385054681489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P01LogY ^ 2) = (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) := pow_two q11EdgeS000G008082P01LogY
  have hBridge10 : (q11EdgeS000G008082P01LogY ^ 2) = N3.frac (301640490977389365649) (1247419657098385054681489) := hBridge9.trans hBridge8
  have hInt11 : (1556055800915452551339098124243225580595239257121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1941054593603906742651707633240833623344238309424248151646038475630133169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90986985797080515305597028103754621191201 : Int) * (301640490977389365649 : Int) * (1941054593603906742651707633240833623344238309424248151646038475630133169 : Int) = (27445359068384119536755884790475829453426607889710238130454449 : Int) * 1556055800915452551339098124243225580595239257121 * 1247419657098385054681489 := rfl
  have hBridge15 : (q11EdgeS000G008082P01LogP2 * (q11EdgeS000G008082P01LogY ^ 2)) = N3.frac (27445359068384119536755884790475829453426607889710238130454449) (1941054593603906742651707633240833623344238309424248151646038475630133169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1941054593603906742651707633240833623344238309424248151646038475630133169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1941054593603906742651707633240833623344238309424248151646038475630133169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27445359068384119536755884790475829453426607889710238130454449 : Int) * 1941054593603906742651707633240833623344238309424248151646038475630133169 = (27445359068384119536755884790475829453426607889710238130454449 : Int) * 1941054593603906742651707633240833623344238309424248151646038475630133169 := rfl
  have hBridge19 : (q11EdgeS000G008082P01LogP2 * (q11EdgeS000G008082P01LogY ^ 2)) = q11EdgeS000G008082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P01LogY ^ 2) 2 q11EdgeS000G008082P01LogP2 q11EdgeS000G008082P01LogP3 q11EdgeS000G008082P01LogP2_exact hBridge19
theorem q11EdgeS000G008082P01LogP4_exact : (q11EdgeS000G008082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G008082P01LogP4 := by
  have hBridge1 : q11EdgeS000G008082P01LogP4 = N3.frac (8278631584438131415142602304077898504218932409241804862388712119785615616199822401) (2421309655562630505110056179748847637657718139175656508610000285239660709466358483577959949208641) := rfl
  have hBridge2 : q11EdgeS000G008082P01LogP3 = N3.frac (27445359068384119536755884790475829453426607889710238130454449) (1941054593603906742651707633240833623344238309424248151646038475630133169) := rfl
  have hBridge3 : q11EdgeS000G008082P01LogY = N3.frac (17367800407) (1116879428183) := rfl
  have hInt4 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17367800407 : Int) * (17367800407 : Int) * (1247419657098385054681489 : Int) = (301640490977389365649 : Int) * 1116879428183 * 1116879428183 := rfl
  have hBridge8 : (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) = N3.frac (301640490977389365649) (1247419657098385054681489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P01LogY ^ 2) = (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) := pow_two q11EdgeS000G008082P01LogY
  have hBridge10 : (q11EdgeS000G008082P01LogY ^ 2) = N3.frac (301640490977389365649) (1247419657098385054681489) := hBridge9.trans hBridge8
  have hInt11 : (1941054593603906742651707633240833623344238309424248151646038475630133169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2421309655562630505110056179748847637657718139175656508610000285239660709466358483577959949208641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27445359068384119536755884790475829453426607889710238130454449 : Int) * (301640490977389365649 : Int) * (2421309655562630505110056179748847637657718139175656508610000285239660709466358483577959949208641 : Int) = (8278631584438131415142602304077898504218932409241804862388712119785615616199822401 : Int) * 1941054593603906742651707633240833623344238309424248151646038475630133169 * 1247419657098385054681489 := rfl
  have hBridge15 : (q11EdgeS000G008082P01LogP3 * (q11EdgeS000G008082P01LogY ^ 2)) = N3.frac (8278631584438131415142602304077898504218932409241804862388712119785615616199822401) (2421309655562630505110056179748847637657718139175656508610000285239660709466358483577959949208641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2421309655562630505110056179748847637657718139175656508610000285239660709466358483577959949208641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2421309655562630505110056179748847637657718139175656508610000285239660709466358483577959949208641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8278631584438131415142602304077898504218932409241804862388712119785615616199822401 : Int) * 2421309655562630505110056179748847637657718139175656508610000285239660709466358483577959949208641 = (8278631584438131415142602304077898504218932409241804862388712119785615616199822401 : Int) * 2421309655562630505110056179748847637657718139175656508610000285239660709466358483577959949208641 := rfl
  have hBridge19 : (q11EdgeS000G008082P01LogP3 * (q11EdgeS000G008082P01LogY ^ 2)) = q11EdgeS000G008082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P01LogY ^ 2) 3 q11EdgeS000G008082P01LogP3 q11EdgeS000G008082P01LogP4 q11EdgeS000G008082P01LogP3_exact hBridge19
theorem q11EdgeS000G008082P01LogP5_exact : (q11EdgeS000G008082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G008082P01LogP5 := by
  have hBridge1 : q11EdgeS000G008082P01LogP5 = N3.frac (2497170495750840807503769022810313041840648864120126844860168613783018867037507315943109154539850103249) (3020389260270945369565469725480059519796822201722765165099401260617285046398341458854076060425275257083926749877861546449) := rfl
  have hBridge2 : q11EdgeS000G008082P01LogP4 = N3.frac (8278631584438131415142602304077898504218932409241804862388712119785615616199822401) (2421309655562630505110056179748847637657718139175656508610000285239660709466358483577959949208641) := rfl
  have hBridge3 : q11EdgeS000G008082P01LogY = N3.frac (17367800407) (1116879428183) := rfl
  have hInt4 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17367800407 : Int) * (17367800407 : Int) * (1247419657098385054681489 : Int) = (301640490977389365649 : Int) * 1116879428183 * 1116879428183 := rfl
  have hBridge8 : (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) = N3.frac (301640490977389365649) (1247419657098385054681489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P01LogY ^ 2) = (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) := pow_two q11EdgeS000G008082P01LogY
  have hBridge10 : (q11EdgeS000G008082P01LogY ^ 2) = N3.frac (301640490977389365649) (1247419657098385054681489) := hBridge9.trans hBridge8
  have hInt11 : (2421309655562630505110056179748847637657718139175656508610000285239660709466358483577959949208641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3020389260270945369565469725480059519796822201722765165099401260617285046398341458854076060425275257083926749877861546449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8278631584438131415142602304077898504218932409241804862388712119785615616199822401 : Int) * (301640490977389365649 : Int) * (3020389260270945369565469725480059519796822201722765165099401260617285046398341458854076060425275257083926749877861546449 : Int) = (2497170495750840807503769022810313041840648864120126844860168613783018867037507315943109154539850103249 : Int) * 2421309655562630505110056179748847637657718139175656508610000285239660709466358483577959949208641 * 1247419657098385054681489 := rfl
  have hBridge15 : (q11EdgeS000G008082P01LogP4 * (q11EdgeS000G008082P01LogY ^ 2)) = N3.frac (2497170495750840807503769022810313041840648864120126844860168613783018867037507315943109154539850103249) (3020389260270945369565469725480059519796822201722765165099401260617285046398341458854076060425275257083926749877861546449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3020389260270945369565469725480059519796822201722765165099401260617285046398341458854076060425275257083926749877861546449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3020389260270945369565469725480059519796822201722765165099401260617285046398341458854076060425275257083926749877861546449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2497170495750840807503769022810313041840648864120126844860168613783018867037507315943109154539850103249 : Int) * 3020389260270945369565469725480059519796822201722765165099401260617285046398341458854076060425275257083926749877861546449 = (2497170495750840807503769022810313041840648864120126844860168613783018867037507315943109154539850103249 : Int) * 3020389260270945369565469725480059519796822201722765165099401260617285046398341458854076060425275257083926749877861546449 := rfl
  have hBridge19 : (q11EdgeS000G008082P01LogP4 * (q11EdgeS000G008082P01LogY ^ 2)) = q11EdgeS000G008082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P01LogY ^ 2) 4 q11EdgeS000G008082P01LogP4 q11EdgeS000G008082P01LogP5 q11EdgeS000G008082P01LogP4_exact hBridge19
theorem q11EdgeS000G008082P01LogP6_exact : (q11EdgeS000G008082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G008082P01LogP6 := by
  have hBridge1 : q11EdgeS000G008082P01LogP6 = N3.frac (753247734392534425846745711691815727375392300510881868990698415575426602265003043741652208918718190399047752916087263893601) (3767692935350827562500235555410754990961059890089101234771553200652050338841373716292737471272364509100272136021993267658547206492422360673982561) := rfl
  have hBridge2 : q11EdgeS000G008082P01LogP5 = N3.frac (2497170495750840807503769022810313041840648864120126844860168613783018867037507315943109154539850103249) (3020389260270945369565469725480059519796822201722765165099401260617285046398341458854076060425275257083926749877861546449) := rfl
  have hBridge3 : q11EdgeS000G008082P01LogY = N3.frac (17367800407) (1116879428183) := rfl
  have hInt4 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17367800407 : Int) * (17367800407 : Int) * (1247419657098385054681489 : Int) = (301640490977389365649 : Int) * 1116879428183 * 1116879428183 := rfl
  have hBridge8 : (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) = N3.frac (301640490977389365649) (1247419657098385054681489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P01LogY ^ 2) = (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) := pow_two q11EdgeS000G008082P01LogY
  have hBridge10 : (q11EdgeS000G008082P01LogY ^ 2) = N3.frac (301640490977389365649) (1247419657098385054681489) := hBridge9.trans hBridge8
  have hInt11 : (3020389260270945369565469725480059519796822201722765165099401260617285046398341458854076060425275257083926749877861546449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3767692935350827562500235555410754990961059890089101234771553200652050338841373716292737471272364509100272136021993267658547206492422360673982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2497170495750840807503769022810313041840648864120126844860168613783018867037507315943109154539850103249 : Int) * (301640490977389365649 : Int) * (3767692935350827562500235555410754990961059890089101234771553200652050338841373716292737471272364509100272136021993267658547206492422360673982561 : Int) = (753247734392534425846745711691815727375392300510881868990698415575426602265003043741652208918718190399047752916087263893601 : Int) * 3020389260270945369565469725480059519796822201722765165099401260617285046398341458854076060425275257083926749877861546449 * 1247419657098385054681489 := rfl
  have hBridge15 : (q11EdgeS000G008082P01LogP5 * (q11EdgeS000G008082P01LogY ^ 2)) = N3.frac (753247734392534425846745711691815727375392300510881868990698415575426602265003043741652208918718190399047752916087263893601) (3767692935350827562500235555410754990961059890089101234771553200652050338841373716292737471272364509100272136021993267658547206492422360673982561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3767692935350827562500235555410754990961059890089101234771553200652050338841373716292737471272364509100272136021993267658547206492422360673982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3767692935350827562500235555410754990961059890089101234771553200652050338841373716292737471272364509100272136021993267658547206492422360673982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (753247734392534425846745711691815727375392300510881868990698415575426602265003043741652208918718190399047752916087263893601 : Int) * 3767692935350827562500235555410754990961059890089101234771553200652050338841373716292737471272364509100272136021993267658547206492422360673982561 = (753247734392534425846745711691815727375392300510881868990698415575426602265003043741652208918718190399047752916087263893601 : Int) * 3767692935350827562500235555410754990961059890089101234771553200652050338841373716292737471272364509100272136021993267658547206492422360673982561 := rfl
  have hBridge19 : (q11EdgeS000G008082P01LogP5 * (q11EdgeS000G008082P01LogY ^ 2)) = q11EdgeS000G008082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P01LogY ^ 2) 5 q11EdgeS000G008082P01LogP5 q11EdgeS000G008082P01LogP6 q11EdgeS000G008082P01LogP5_exact hBridge19
def q11EdgeS000G008082P01LogPositive : QI := ⟨((1558444978361 : Rat) / 1099511627776), ((1558444978363 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G008082P01LogPositive_exact : logPos q11EdgeS000G008082P01LogArgument q11EdgeS000G008082P01LogK = q11EdgeS000G008082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G008082P01LogArgument q11EdgeS000G008082P01LogK q11EdgeS000G008082P01LogDown q11EdgeS000G008082P01LogUp q11EdgeS000G008082P01LogY q11EdgeS000G008082P01LogH0 q11EdgeS000G008082P01LogP6 q11EdgeS000G008082P01LogPositive
    q11EdgeS000G008082P01LogDown_exact q11EdgeS000G008082P01LogUp_exact q11EdgeS000G008082P01LogY_exact q11EdgeS000G008082P01LogH0_exact q11EdgeS000G008082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P01LogDown = N3.frac (567123614295) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G008082P01LogUp = N3.frac (1134247228591) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G008082P01LogY = N3.frac (17367800407) (1116879428183) := rfl
  have hBridge7 : q11EdgeS000G008082P01LogH0 = N3.frac (10466492480864664772517385632261149093513068670777907094407077246014695275389901429998200278877073330410359099780095265918252) (10465648786838825705544352598788406236095988928969381297069425368038892685770253154929373549373578765795806188326790258445785) := rfl
  have hBridge8 : q11EdgeS000G008082P01LogP6 = N3.frac (753247734392534425846745711691815727375392300510881868990698415575426602265003043741652208918718190399047752916087263893601) (3767692935350827562500235555410754990961059890089101234771553200652050338841373716292737471272364509100272136021993267658547206492422360673982561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (567123614295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567123614294 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G008082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1116879428183 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116879428182 rfl
  have hInt15 : (0 : Int) * 1116879428183 ≤ (17367800407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17367800407 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G008082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10465648786838825705544352598788406236095988928969381297069425368038892685770253154929373549373578765795806188326790258445785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11688867832608655310191578063279725175580799409287221186586194658707672786987581444588670437574767769790330894557918313392703137106558655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17367800407 : Int) * (10466492480864664772517385632261149093513068670777907094407077246014695275389901429998200278877073330410359099780095265918252 : Int) * (11688867832608655310191578063279725175580799409287221186586194658707672786987581444588670437574767769790330894557918313392703137106558655 : Int) = (181779952369023764548046012598561137556603955120155483840851423617014463731897707139612624812748747690869880250176892169913790314328564 : Int) * 1116879428183 * 10465648786838825705544352598788406236095988928969381297069425368038892685770253154929373549373578765795806188326790258445785 := rfl
  have hBridge21 : (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogH0) = N3.frac (181779952369023764548046012598561137556603955120155483840851423617014463731897707139612624812748747690869880250176892169913790314328564) (11688867832608655310191578063279725175580799409287221186586194658707672786987581444588670437574767769790330894557918313392703137106558655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (11688867832608655310191578063279725175580799409287221186586194658707672786987581444588670437574767769790330894557918313392703137106558655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11688867832608655310191578063279725175580799409287221186586194658707672786987581444588670437574767769790330894557918313392703137106558655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (181779952369023764548046012598561137556603955120155483840851423617014463731897707139612624812748747690869880250176892169913790314328564 : Int) * (11688867832608655310191578063279725175580799409287221186586194658707672786987581444588670437574767769790330894557918313392703137106558655 : Int) = (363559904738047529096092025197122275113207910240310967681702847234028927463795414279225249625497495381739760500353784339827580628657128 : Int) * 1 * 11688867832608655310191578063279725175580799409287221186586194658707672786987581444588670437574767769790330894557918313392703137106558655 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogH0)) = N3.frac (363559904738047529096092025197122275113207910240310967681702847234028927463795414279225249625497495381739760500353784339827580628657128) (11688867832608655310191578063279725175580799409287221186586194658707672786987581444588670437574767769790330894557918313392703137106558655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3767692935350827562500235555410754990961059890089101234771553200652050338841373716292737471272364509100272136021993267658547206492422360673982561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4208058731203761074501098780929969445992901903662332216012051575379025445191684870995238297550415862374255443089931837094353871279768711312080629214993916663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17367800407 : Int) * (753247734392534425846745711691815727375392300510881868990698415575426602265003043741652208918718190399047752916087263893601 : Int) * (4208058731203761074501098780929969445992901903662332216012051575379025445191684870995238297550415862374255443089931837094353871279768711312080629214993916663 : Int) = (13082256307954487298982621491146621848479339438597560432185572621245149282016746984952506036910962817130885055508455818698799852495607 : Int) * 1116879428183 * 3767692935350827562500235555410754990961059890089101234771553200652050338841373716292737471272364509100272136021993267658547206492422360673982561 := rfl
  have hBridge31 : (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogP6) = N3.frac (13082256307954487298982621491146621848479339438597560432185572621245149282016746984952506036910962817130885055508455818698799852495607) (4208058731203761074501098780929969445992901903662332216012051575379025445191684870995238297550415862374255443089931837094353871279768711312080629214993916663) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1116879428183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17367800407 : Int) * (17367800407 : Int) * (1247419657098385054681489 : Int) = (301640490977389365649 : Int) * 1116879428183 * 1116879428183 := rfl
  have hBridge36 : (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) = N3.frac (301640490977389365649) (1247419657098385054681489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G008082P01LogY ^ 2) = (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogY) := pow_two q11EdgeS000G008082P01LogY
  have hBridge38 : (q11EdgeS000G008082P01LogY ^ 2) = N3.frac (301640490977389365649) (1247419657098385054681489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1247419657098385054681489 - (301640490977389365649 : Int) * 1) * (1247419657098385054681489 : Int) = (1247118016607407665315840 : Int) * 1 * 1247419657098385054681489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G008082P01LogY ^ 2)) = N3.frac (1247118016607407665315840) (1247419657098385054681489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4208058731203761074501098780929969445992901903662332216012051575379025445191684870995238297550415862374255443089931837094353871279768711312080629214993916663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1247419657098385054681489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4207041173965089245386502629492342897907199518975979234589469239962319125119084084833546093645940880843395620829377594441483014418782213870490472624192225280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1247118016607407665315840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13082256307954487298982621491146621848479339438597560432185572621245149282016746984952506036910962817130885055508455818698799852495607 : Int) * 1247419657098385054681489 * (4207041173965089245386502629492342897907199518975979234589469239962319125119084084833546093645940880843395620829377594441483014418782213870490472624192225280 : Int) = (13082256307954487298982621491146621848479339438597560432185572621245149282016746984952506036910962817130885055508455818698799852495607 : Int) * 4208058731203761074501098780929969445992901903662332216012051575379025445191684870995238297550415862374255443089931837094353871279768711312080629214993916663 * (1247118016607407665315840 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogP6) / ((1 : Rat) - (q11EdgeS000G008082P01LogY ^ 2))) = N3.frac (13082256307954487298982621491146621848479339438597560432185572621245149282016746984952506036910962817130885055508455818698799852495607) (4207041173965089245386502629492342897907199518975979234589469239962319125119084084833546093645940880843395620829377594441483014418782213870490472624192225280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4207041173965089245386502629492342897907199518975979234589469239962319125119084084833546093645940880843395620829377594441483014418782213870490472624192225280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2103520586982544622693251314746171448953599759487989617294734619981159562559542042416773046822970440421697810414688797220741507209391106935245236312096112640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (13082256307954487298982621491146621848479339438597560432185572621245149282016746984952506036910962817130885055508455818698799852495607 : Int) * (2103520586982544622693251314746171448953599759487989617294734619981159562559542042416773046822970440421697810414688797220741507209391106935245236312096112640 : Int) = (13082256307954487298982621491146621848479339438597560432185572621245149282016746984952506036910962817130885055508455818698799852495607 : Int) * 1 * 4207041173965089245386502629492342897907199518975979234589469239962319125119084084833546093645940880843395620829377594441483014418782213870490472624192225280 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogP6) / ((1 : Rat) - (q11EdgeS000G008082P01LogY ^ 2)))) = N3.frac (13082256307954487298982621491146621848479339438597560432185572621245149282016746984952506036910962817130885055508455818698799852495607) (2103520586982544622693251314746171448953599759487989617294734619981159562559542042416773046822970440421697810414688797220741507209391106935245236312096112640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G008082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G008082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G008082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G008082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1134247228591 : Int) * 549755813888 - (567123614295 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G008082P01LogUp - q11EdgeS000G008082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134247228590 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (567123614295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1134247228590 : Int) = (1 : Int) * 1099511627776 * (567123614295 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G008082P01LogUp - q11EdgeS000G008082P01LogDown) / q11EdgeS000G008082P01LogDown) = N3.frac (1) (1134247228590) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11688867832608655310191578063279725175580799409287221186586194658707672786987581444588670437574767769790330894557918313392703137106558655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2103520586982544622693251314746171448953599759487989617294734619981159562559542042416773046822970440421697810414688797220741507209391106935245236312096112640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (69416179370423972548877293386623657815468792063103657370726242459378265564464887399753510545158024533916027743684730308284469737909906528863092798299171717120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((363559904738047529096092025197122275113207910240310967681702847234028927463795414279225249625497495381739760500353784339827580628657128 : Int) * 2103520586982544622693251314746171448953599759487989617294734619981159562559542042416773046822970440421697810414688797220741507209391106935245236312096112640 - (13082256307954487298982621491146621848479339438597560432185572621245149282016746984952506036910962817130885055508455818698799852495607 : Int) * 11688867832608655310191578063279725175580799409287221186586194658707672786987581444588670437574767769790330894557918313392703137106558655) * (69416179370423972548877293386623657815468792063103657370726242459378265564464887399753510545158024533916027743684730308284469737909906528863092798299171717120 : Int) = (2159057653880437653044364506670403644244871361579663704472323203073700801458684045291306073908322923461213299293183554077155880373601014833035555175539965481 : Int) * 11688867832608655310191578063279725175580799409287221186586194658707672786987581444588670437574767769790330894557918313392703137106558655 * 2103520586982544622693251314746171448953599759487989617294734619981159562559542042416773046822970440421697810414688797220741507209391106935245236312096112640 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogP6) / ((1 : Rat) - (q11EdgeS000G008082P01LogY ^ 2))))) = N3.frac (2159057653880437653044364506670403644244871361579663704472323203073700801458684045291306073908322923461213299293183554077155880373601014833035555175539965481) (69416179370423972548877293386623657815468792063103657370726242459378265564464887399753510545158024533916027743684730308284469737909906528863092798299171717120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G008082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (69416179370423972548877293386623657815468792063103657370726242459378265564464887399753510545158024533916027743684730308284469737909906528863092798299171717120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (6620042740862271551978806818640104085490111547766080605576156850755526119657982578254080824390222981826403402679894476726958249846449520956334380941312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2159057653880437653044364506670403644244871361579663704472323203073700801458684045291306073908322923461213299293183554077155880373601014833035555175539965481 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 69416179370423972548877293386623657815468792063103657370726242459378265564464887399753510545158024533916027743684730308284469737909906528863092798299171717120) * (6620042740862271551978806818640104085490111547766080605576156850755526119657982578254080824390222981826403402679894476726958249846449520956334380941312000000000000000000000 : Int) = (9383231705244643180712111262829103500278103096342376149582497087487567566289446429775508709243345804886970145375731041892927447697627357065447743030727881044998130813135833 : Int) * 69416179370423972548877293386623657815468792063103657370726242459378265564464887399753510545158024533916027743684730308284469737909906528863092798299171717120 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogP6) / ((1 : Rat) - (q11EdgeS000G008082P01LogY ^ 2))))) + ((q11EdgeS000G008082P01LogK : Rat) * L2.lo)) = N3.frac (9383231705244643180712111262829103500278103096342376149582497087487567566289446429775508709243345804886970145375731041892927447697627357065447743030727881044998130813135833) (6620042740862271551978806818640104085490111547766080605576156850755526119657982578254080824390222981826403402679894476726958249846449520956334380941312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11688867832608655310191578063279725175580799409287221186586194658707672786987581444588670437574767769790330894557918313392703137106558655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2103520586982544622693251314746171448953599759487989617294734619981159562559542042416773046822970440421697810414688797220741507209391106935245236312096112640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (69416179370423972548877293386623657815468792063103657370726242459378265564464887399753510545158024533916027743684730308284469737909906528863092798299171717120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((363559904738047529096092025197122275113207910240310967681702847234028927463795414279225249625497495381739760500353784339827580628657128 : Int) * 2103520586982544622693251314746171448953599759487989617294734619981159562559542042416773046822970440421697810414688797220741507209391106935245236312096112640 + (13082256307954487298982621491146621848479339438597560432185572621245149282016746984952506036910962817130885055508455818698799852495607 : Int) * 11688867832608655310191578063279725175580799409287221186586194658707672786987581444588670437574767769790330894557918313392703137106558655) * (69416179370423972548877293386623657815468792063103657370726242459378265564464887399753510545158024533916027743684730308284469737909906528863092798299171717120 : Int) = (2159057653880437653045227935586728640406604214598079381514322839476648240447208293084308253760936028762220164691619677623086518787264572917069675965804675543 : Int) * 11688867832608655310191578063279725175580799409287221186586194658707672786987581444588670437574767769790330894557918313392703137106558655 * 2103520586982544622693251314746171448953599759487989617294734619981159562559542042416773046822970440421697810414688797220741507209391106935245236312096112640 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogP6) / ((1 : Rat) - (q11EdgeS000G008082P01LogY ^ 2))))) = N3.frac (2159057653880437653045227935586728640406604214598079381514322839476648240447208293084308253760936028762220164691619677623086518787264572917069675965804675543) (69416179370423972548877293386623657815468792063103657370726242459378265564464887399753510545158024533916027743684730308284469737909906528863092798299171717120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (69416179370423972548877293386623657815468792063103657370726242459378265564464887399753510545158024533916027743684730308284469737909906528863092798299171717120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134247228590 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (69416179370423972548877293386623657815468792063103657370726242459378265564464887399753510545158024533916027743684730308284469737909906528863092798299171717120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2159057653880437653045227935586728640406604214598079381514322839476648240447208293084308253760936028762220164691619677623086518787264572917069675965804675543 : Int) * 1134247228590 + (1 : Int) * 69416179370423972548877293386623657815468792063103657370726242459378265564464887399753510545158024533916027743684730308284469737909906528863092798299171717120) * (69416179370423972548877293386623657815468792063103657370726242459378265564464887399753510545158024533916027743684730308284469737909906528863092798299171717120 : Int) = (2159057653941637872557085400789086965162617853460083058489164419566072721903042912506029654644922041045960369950035620290234323476161961142787647458779300311 : Int) * 69416179370423972548877293386623657815468792063103657370726242459378265564464887399753510545158024533916027743684730308284469737909906528863092798299171717120 * 1134247228590 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogP6) / ((1 : Rat) - (q11EdgeS000G008082P01LogY ^ 2))))) + ((q11EdgeS000G008082P01LogUp - q11EdgeS000G008082P01LogDown) / q11EdgeS000G008082P01LogDown)) = N3.frac (2159057653941637872557085400789086965162617853460083058489164419566072721903042912506029654644922041045960369950035620290234323476161961142787647458779300311) (69416179370423972548877293386623657815468792063103657370726242459378265564464887399753510545158024533916027743684730308284469737909906528863092798299171717120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G008082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (69416179370423972548877293386623657815468792063103657370726242459378265564464887399753510545158024533916027743684730308284469737909906528863092798299171717120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (6620042740862271551978806818640104085490111547766080605576156850755526119657982578254080824390222981826403402679894476726958249846449520956334380941312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2159057653941637872557085400789086965162617853460083058489164419566072721903042912506029654644922041045960369950035620290234323476161961142787647458779300311 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 69416179370423972548877293386623657815468792063103657370726242459378265564464887399753510545158024533916027743684730308284469737909906528863092798299171717120) * (6620042740862271551978806818640104085490111547766080605576156850755526119657982578254080824390222981826403402679894476726958249846449520956334380941312000000000000000000000 : Int) = (9383231705250479688476122002428286703595316257682485657109636636801930972965339388620025474062064609473786369640559544097909299140911430601969753048033173926746920180487207 : Int) * 69416179370423972548877293386623657815468792063103657370726242459378265564464887399753510545158024533916027743684730308284469737909906528863092798299171717120 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogP6) / ((1 : Rat) - (q11EdgeS000G008082P01LogY ^ 2))))) + ((q11EdgeS000G008082P01LogUp - q11EdgeS000G008082P01LogDown) / q11EdgeS000G008082P01LogDown)) + ((q11EdgeS000G008082P01LogK : Rat) * L2.hi)) = N3.frac (9383231705250479688476122002428286703595316257682485657109636636801930972965339388620025474062064609473786369640559544097909299140911430601969753048033173926746920180487207) (6620042740862271551978806818640104085490111547766080605576156850755526119657982578254080824390222981826403402679894476726958249846449520956334380941312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (6620042740862271551978806818640104085490111547766080605576156850755526119657982578254080824390222981826403402679894476726958249846449520956334380941312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558444978361 : Int) * 6620042740862271551978806818640104085490111547766080605576156850755526119657982578254080824390222981826403402679894476726958249846449520956334380941312000000000000000000000 ≤ (9383231705244643180712111262829103500278103096342376149582497087487567566289446429775508709243345804886970145375731041892927447697627357065447743030727881044998130813135833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 911940624154102224674289539131819011166044788215096248996686922137072484325275631849747295319293086860479805157238532586903560625872174017661422943558713228362224823697408 rfl
  have hInt114 : (9383231705244643180712111262829103500278103096342376149582497087487567566289446429775508709243345804886970145375731041892927447697627357065447743030727881044998130813135833 : Int) * 1099511627776 < ((1558444978361 : Int)+1) * 6620042740862271551978806818640104085490111547766080605576156850755526119657982578254080824390222981826403402679894476726958249846449520956334380941312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5708102116708169327304517279508285074324066759550984356579469928618453635332706946404333529070929894965923597522655944140054689220577346938672957997753286771637775176302591 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogP6) / ((1 : Rat) - (q11EdgeS000G008082P01LogY ^ 2))))) + ((q11EdgeS000G008082P01LogK : Rat) * L2.lo))) = N3.frac (1558444978361) 1099511627776 := root129_rdn_cert (1558444978361 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (6620042740862271551978806818640104085490111547766080605576156850755526119657982578254080824390222981826403402679894476726958249846449520956334380941312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558444978363 : Int)-1) * 6620042740862271551978806818640104085490111547766080605576156850755526119657982578254080824390222981826403402679894476726958249846449520956334380941312000000000000000000000 < (9383231705250479688476122002428286703595316257682485657109636636801930972965339388620025474062064609473786369640559544097909299140911430601969753048033173926746920180487207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 709206035426541039739068399838720830710651419707946007163264082801278802138897231546548857000231955821931767356944752803431948096822872840047547554283992042232681313861631 rfl
  have hInt118 : (9383231705250479688476122002428286703595316257682485657109636636801930972965339388620025474062064609473786369640559544097909299140911430601969753048033173926746920180487207 : Int) * 1099511627776 ≤ (1558444978363 : Int) * 6620042740862271551978806818640104085490111547766080605576156850755526119657982578254080824390222981826403402679894476726958249846449520956334380941312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5910836705435730512239738418801383254779460128058134598412892767954247317519085346707531967389991026004471635322949723923526301749626648116286833387028007957767318686138368 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogP6) / ((1 : Rat) - (q11EdgeS000G008082P01LogY ^ 2))))) + ((q11EdgeS000G008082P01LogUp - q11EdgeS000G008082P01LogDown) / q11EdgeS000G008082P01LogDown)) + ((q11EdgeS000G008082P01LogK : Rat) * L2.hi))) = N3.frac (1558444978363) 1099511627776 := root129_rup_cert (1558444978363 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G008082P01LogPositive.lo = N3.frac (1558444978361) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G008082P01LogPositive.hi = N3.frac (1558444978363) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558444978361 : Int) * 1099511627776 = (1558444978361 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogP6) / ((1 : Rat) - (q11EdgeS000G008082P01LogY ^ 2))))) + ((q11EdgeS000G008082P01LogK : Rat) * L2.lo))) = q11EdgeS000G008082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558444978363 : Int) * 1099511627776 = (1558444978363 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G008082P01LogY * q11EdgeS000G008082P01LogP6) / ((1 : Rat) - (q11EdgeS000G008082P01LogY ^ 2))))) + ((q11EdgeS000G008082P01LogUp - q11EdgeS000G008082P01LogDown) / q11EdgeS000G008082P01LogDown)) + ((q11EdgeS000G008082P01LogK : Rat) * L2.hi))) = q11EdgeS000G008082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G008082P01LogValue : QI := ⟨((1558444978361 : Rat) / 1099511627776), ((1558444978363 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G008082P01LogValue_exact : logI q11EdgeS000G008082P01LogArgument = q11EdgeS000G008082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G008082P01LogArgument q11EdgeS000G008082P01LogK q11EdgeS000G008082P01LogPositive q11EdgeS000G008082P01LogValue q11EdgeS000G008082P01LogK_exact q11EdgeS000G008082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P01LogArgument = N3.frac (25791988509402754547310608051323045561772129) (6250531311587189193220491679820829006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6250531311587189193220491679820829006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250531311587189193220491679820829006249999 rfl
  have hInt7 : (0 : Int) * 6250531311587189193220491679820829006250000 < (25791988509402754547310608051323045561772129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25791988509402754547310608051323045561772128 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G008082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082P01LogPositive.lo = N3.frac (1558444978361) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G008082P01LogPositive.hi = N3.frac (1558444978363) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G008082P01LogValue.lo = N3.frac (1558444978361) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G008082P01LogValue.hi = N3.frac (1558444978363) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1558444978361 : Int) * 1099511627776 = (1558444978361 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G008082P01LogPositive.lo = q11EdgeS000G008082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1558444978363 : Int) * 1099511627776 = (1558444978363 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G008082P01LogPositive.hi = q11EdgeS000G008082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G008082P01AtanMagnitude : Rat := ((5078444192216909314127 : Rat) / 37324200475000000000)
def q11EdgeS000G008082P01AtanReduced : Rat := ((37324200475000000000 : Rat) / 5078444192216909314127)
def q11EdgeS000G008082P01AtanRatio : Rat := ((37324200475000000000 : Rat) / 5078444192216909314127)
def q11EdgeS000G008082P01AtanDown : Rat := ((8080898571 : Rat) / 1099511627776)
def q11EdgeS000G008082P01AtanUp : Rat := ((2020224643 : Rat) / 274877906944)
def q11EdgeS000G008082P01AtanIndex : Nat := 0
theorem q11EdgeS000G008082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G008082P01AtanArgument = q11EdgeS000G008082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G008082P01AtanArgument = N3.frac (5078444192216909314127) (37324200475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37324200475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37324200474999999999 rfl
  have hInt5 : (0 : Int) * 37324200475000000000 ≤ (5078444192216909314127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078444192216909314127 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G008082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G008082P01AtanMagnitude = N3.frac (5078444192216909314127) (37324200475000000000) := rfl
  have hInt8 : (37324200475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37324200475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078444192216909314127 : Int) * 37324200475000000000 = (5078444192216909314127 : Int) * 37324200475000000000 := rfl
  have hBridge11 : q11EdgeS000G008082P01AtanArgument = q11EdgeS000G008082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G008082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G008082P01AtanMagnitude = q11EdgeS000G008082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G008082P01AtanMagnitude = N3.frac (5078444192216909314127) (37324200475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37324200475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37324200474999999999 rfl
  have hInt5 : (1 : Int) * 37324200475000000000 < (5078444192216909314127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5041119991741909314126 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G008082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (37324200475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5078444192216909314127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078444192216909314127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 37324200475000000000 * (5078444192216909314127 : Int) = (37324200475000000000 : Int) * 1 * (5078444192216909314127 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G008082P01AtanMagnitude) = N3.frac (37324200475000000000) (5078444192216909314127) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G008082P01AtanReduced = N3.frac (37324200475000000000) (5078444192216909314127) := rfl
  have hInt14 : (5078444192216909314127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5078444192216909314127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37324200475000000000 : Int) * 5078444192216909314127 = (37324200475000000000 : Int) * 5078444192216909314127 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G008082P01AtanMagnitude) = q11EdgeS000G008082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G008082P01AtanIndex_exact : atIdx q11EdgeS000G008082P01AtanReduced = q11EdgeS000G008082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G008082P01AtanReduced = N3.frac (37324200475000000000) (5078444192216909314127) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5078444192216909314127 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5078444192216909314126 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (37324200475000000000 : Int) * 8 < (1 : Int) * 5078444192216909314127 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4779850588416909314126 rfl
  have hBridge13 : q11EdgeS000G008082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G008082P01AtanIndex]
theorem q11EdgeS000G008082P01AtanRatio_exact : (q11EdgeS000G008082P01AtanReduced - (q11EdgeS000G008082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G008082P01AtanReduced * ((q11EdgeS000G008082P01AtanIndex : Rat) / 4)) = q11EdgeS000G008082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G008082P01AtanReduced = N3.frac (37324200475000000000) (5078444192216909314127) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G008082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G008082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G008082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G008082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5078444192216909314127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5078444192216909314127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((37324200475000000000 : Int) * 1 - (0 : Int) * 5078444192216909314127) * (5078444192216909314127 : Int) = (37324200475000000000 : Int) * 5078444192216909314127 * 1 := rfl
  have hBridge16 : (q11EdgeS000G008082P01AtanReduced - ((q11EdgeS000G008082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (37324200475000000000) (5078444192216909314127) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5078444192216909314127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37324200475000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5078444192216909314127 * 1 := rfl
  have hBridge22 : (q11EdgeS000G008082P01AtanReduced * ((q11EdgeS000G008082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G008082P01AtanReduced * ((q11EdgeS000G008082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5078444192216909314127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5078444192216909314127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37324200475000000000 : Int) * 1 * (5078444192216909314127 : Int) = (37324200475000000000 : Int) * 5078444192216909314127 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082P01AtanReduced - ((q11EdgeS000G008082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082P01AtanReduced * ((q11EdgeS000G008082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37324200475000000000) (5078444192216909314127) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G008082P01AtanRatio = N3.frac (37324200475000000000) (5078444192216909314127) := rfl
  have hInt35 : (5078444192216909314127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5078444192216909314127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37324200475000000000 : Int) * 5078444192216909314127 = (37324200475000000000 : Int) * 5078444192216909314127 := rfl
  have hBridge38 : ((q11EdgeS000G008082P01AtanReduced - ((q11EdgeS000G008082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082P01AtanReduced * ((q11EdgeS000G008082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G008082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G008082P01AtanDown_exact : rdn q11EdgeS000G008082P01AtanRatio = q11EdgeS000G008082P01AtanDown := by
  have hBridge1 : q11EdgeS000G008082P01AtanRatio = N3.frac (37324200475000000000) (5078444192216909314127) := rfl
  have hInt2 : 0 < (5078444192216909314127 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8080898571 : Int) * 5078444192216909314127 ≤ (37324200475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3916130595034535587483 rfl
  have hInt4 : (37324200475000000000 : Int) * 1099511627776 < ((8080898571 : Int)+1) * 5078444192216909314127 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162313597182373726643 rfl
  have hBridge5 : (rdn q11EdgeS000G008082P01AtanRatio) = N3.frac (8080898571) 1099511627776 := root129_rdn_cert (8080898571 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082P01AtanDown = N3.frac (8080898571) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8080898571 : Int) * 1099511627776 = (8080898571 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G008082P01AtanRatio) = q11EdgeS000G008082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G008082P01AtanUp_exact : rup q11EdgeS000G008082P01AtanRatio = q11EdgeS000G008082P01AtanUp := by
  have hBridge1 : q11EdgeS000G008082P01AtanRatio = N3.frac (37324200475000000000) (5078444192216909314127) := rfl
  have hInt2 : 0 < (5078444192216909314127 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8080898572 : Int)-1) * 5078444192216909314127 < (37324200475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3916130595034535587482 rfl
  have hInt4 : (37324200475000000000 : Int) * 1099511627776 ≤ (8080898572 : Int) * 5078444192216909314127 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1162313597182373726644 rfl
  have hBridge5 : (rup q11EdgeS000G008082P01AtanRatio) = N3.frac (8080898572) 1099511627776 := root129_rup_cert (8080898572 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082P01AtanUp = N3.frac (2020224643) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8080898572 : Int) * 274877906944 = (2020224643 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G008082P01AtanRatio) = q11EdgeS000G008082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G008082P01AtanH0 : Rat := ((994148303463553627878320520122252466796648842021664385739223091487132543135512341124694351464976363780026207263599164001877 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G008082P01AtanH1 : Rat := ((822328357830442554181224150835371311225996873967317339160098480013885359678573467991341866562022089 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G008082P01AtanH2 : Rat := ((136041975151229873523153396048667387559245979026403950619603875491535013477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G008082P01AtanH3 : Rat := ((16075842630965678680678491318875759892127898605655 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G008082P01AtanH4 : Rat := ((13297596307465487813189567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G008082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082P01AtanP1 : Rat := ((65300921714789842041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G008082P01AtanP2 : Rat := ((4264210376801111524368157806997731045681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G008082P01AtanP3 : Rat := ((278456867990883878028214245246632323387331510788723745274921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G008082P01AtanP4 : Rat := ((18183490137618277525729530403685733766708940908060617638195472711287701708753761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G008082P01AtanP5 : Rat := ((1187398665978264312085989476828891560066525583541998471698061131336094445137556657619907612154666201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G008082P01AtanP6 : Rat := ((77538227331292530454944212408526723633182569680424827694146262665069452924155125153993298825432178481918466473871556241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G008082P01AtanH6_exact : hsum (-q11EdgeS000G008082P01AtanDown ^ 2) 6 0 = q11EdgeS000G008082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G008082P01AtanDown = N3.frac (8080898571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8080898571 : Int) * (8080898571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (65300921714789842041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P01AtanDown ^ 2) = (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) := pow_two q11EdgeS000G008082P01AtanDown
  have hBridge8 : (q11EdgeS000G008082P01AtanDown ^ 2) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P01AtanDown ^ 2)) = N3.frac (-65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G008082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G008082P01AtanH5_exact : hsum (-q11EdgeS000G008082P01AtanDown ^ 2) 5 1 = q11EdgeS000G008082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G008082P01AtanDown = N3.frac (8080898571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8080898571 : Int) * (8080898571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (65300921714789842041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P01AtanDown ^ 2) = (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) := pow_two q11EdgeS000G008082P01AtanDown
  have hBridge8 : (q11EdgeS000G008082P01AtanDown ^ 2) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P01AtanDown ^ 2)) = N3.frac (-65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-65300921714789842041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P01AtanDown ^ 2)) * q11EdgeS000G008082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082P01AtanDown ^ 2)) * q11EdgeS000G008082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082P01AtanDown ^ 2)) * q11EdgeS000G008082P01AtanH6)) = q11EdgeS000G008082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P01AtanDown ^ 2) 5 0 q11EdgeS000G008082P01AtanH6 q11EdgeS000G008082P01AtanH5 q11EdgeS000G008082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fa468a186fa94db8 : q11EdgeS000G008082P01AtanH4 = N3.frac (13297596307465487813189567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G008082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P01AtanH4_exact : hsum (-q11EdgeS000G008082P01AtanDown ^ 2) 4 2 = q11EdgeS000G008082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G008082P01AtanDown = N3.frac (8080898571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8080898571 : Int) * (8080898571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (65300921714789842041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P01AtanDown ^ 2) = (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) := pow_two q11EdgeS000G008082P01AtanDown
  have hBridge8 : (q11EdgeS000G008082P01AtanDown ^ 2) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P01AtanDown ^ 2)) = N3.frac (-65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P01AtanH4 = N3.frac (13297596307465487813189567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa468a186fa94db8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-65300921714789842041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-65300921714789842041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P01AtanDown ^ 2)) * q11EdgeS000G008082P01AtanH5) = N3.frac (-65300921714789842041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-65300921714789842041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297596307465487813189567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082P01AtanDown ^ 2)) * q11EdgeS000G008082P01AtanH5)) = N3.frac (13297596307465487813189567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297596307465487813189567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297596307465487813189567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082P01AtanDown ^ 2)) * q11EdgeS000G008082P01AtanH5)) = q11EdgeS000G008082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P01AtanDown ^ 2) 4 1 q11EdgeS000G008082P01AtanH5 q11EdgeS000G008082P01AtanH4 q11EdgeS000G008082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2967ebfd57ee3bae : q11EdgeS000G008082P01AtanH3 = N3.frac (16075842630965678680678491318875759892127898605655) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G008082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P01AtanH3_exact : hsum (-q11EdgeS000G008082P01AtanDown ^ 2) 3 3 = q11EdgeS000G008082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G008082P01AtanDown = N3.frac (8080898571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8080898571 : Int) * (8080898571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (65300921714789842041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P01AtanDown ^ 2) = (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) := pow_two q11EdgeS000G008082P01AtanDown
  have hBridge8 : (q11EdgeS000G008082P01AtanDown ^ 2) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P01AtanDown ^ 2)) = N3.frac (-65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P01AtanH3 = N3.frac (16075842630965678680678491318875759892127898605655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2967ebfd57ee3bae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P01AtanH4 = N3.frac (13297596307465487813189567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa468a186fa94db8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-65300921714789842041 : Int) * (13297596307465487813189567 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-96482810607631366005977286193332012479909583 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P01AtanDown ^ 2)) * q11EdgeS000G008082P01AtanH4) = N3.frac (-96482810607631366005977286193332012479909583) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-96482810607631366005977286193332012479909583 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075842630965678680678491318875759892127898605655 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082P01AtanDown ^ 2)) * q11EdgeS000G008082P01AtanH4)) = N3.frac (16075842630965678680678491318875759892127898605655) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075842630965678680678491318875759892127898605655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075842630965678680678491318875759892127898605655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082P01AtanDown ^ 2)) * q11EdgeS000G008082P01AtanH4)) = q11EdgeS000G008082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P01AtanDown ^ 2) 3 2 q11EdgeS000G008082P01AtanH4 q11EdgeS000G008082P01AtanH3 q11EdgeS000G008082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d591049bbbc79c29 : q11EdgeS000G008082P01AtanH2 = N3.frac (136041975151229873523153396048667387559245979026403950619603875491535013477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G008082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P01AtanH2_exact : hsum (-q11EdgeS000G008082P01AtanDown ^ 2) 2 4 = q11EdgeS000G008082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G008082P01AtanDown = N3.frac (8080898571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8080898571 : Int) * (8080898571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (65300921714789842041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P01AtanDown ^ 2) = (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) := pow_two q11EdgeS000G008082P01AtanDown
  have hBridge8 : (q11EdgeS000G008082P01AtanDown ^ 2) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P01AtanDown ^ 2)) = N3.frac (-65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P01AtanH2 = N3.frac (136041975151229873523153396048667387559245979026403950619603875491535013477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d591049bbbc79c29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P01AtanH3 = N3.frac (16075842630965678680678491318875759892127898605655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2967ebfd57ee3bae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-65300921714789842041 : Int) * (16075842630965678680678491318875759892127898605655 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-1049767341143970952102301707467631894056206603741831151960401599341855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P01AtanDown ^ 2)) * q11EdgeS000G008082P01AtanH3) = N3.frac (-1049767341143970952102301707467631894056206603741831151960401599341855) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-1049767341143970952102301707467631894056206603741831151960401599341855 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136041975151229873523153396048667387559245979026403950619603875491535013477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082P01AtanDown ^ 2)) * q11EdgeS000G008082P01AtanH3)) = N3.frac (136041975151229873523153396048667387559245979026403950619603875491535013477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136041975151229873523153396048667387559245979026403950619603875491535013477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136041975151229873523153396048667387559245979026403950619603875491535013477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082P01AtanDown ^ 2)) * q11EdgeS000G008082P01AtanH3)) = q11EdgeS000G008082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P01AtanDown ^ 2) 2 3 q11EdgeS000G008082P01AtanH3 q11EdgeS000G008082P01AtanH2 q11EdgeS000G008082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b737c1ec36a45334 : q11EdgeS000G008082P01AtanH1 = N3.frac (822328357830442554181224150835371311225996873967317339160098480013885359678573467991341866562022089) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G008082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P01AtanH1_exact : hsum (-q11EdgeS000G008082P01AtanDown ^ 2) 1 5 = q11EdgeS000G008082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G008082P01AtanDown = N3.frac (8080898571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8080898571 : Int) * (8080898571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (65300921714789842041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P01AtanDown ^ 2) = (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) := pow_two q11EdgeS000G008082P01AtanDown
  have hBridge8 : (q11EdgeS000G008082P01AtanDown ^ 2) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P01AtanDown ^ 2)) = N3.frac (-65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P01AtanH1 = N3.frac (822328357830442554181224150835371311225996873967317339160098480013885359678573467991341866562022089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b737c1ec36a45334
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P01AtanH2 = N3.frac (136041975151229873523153396048667387559245979026403950619603875491535013477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d591049bbbc79c29
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-65300921714789842041 : Int) * (136041975151229873523153396048667387559245979026403950619603875491535013477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-8883666369275846953068679968750965348122379997992423170846332556411582324381255832845636186557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P01AtanDown ^ 2)) * q11EdgeS000G008082P01AtanH2) = N3.frac (-8883666369275846953068679968750965348122379997992423170846332556411582324381255832845636186557) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-8883666369275846953068679968750965348122379997992423170846332556411582324381255832845636186557 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822328357830442554181224150835371311225996873967317339160098480013885359678573467991341866562022089 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082P01AtanDown ^ 2)) * q11EdgeS000G008082P01AtanH2)) = N3.frac (822328357830442554181224150835371311225996873967317339160098480013885359678573467991341866562022089) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822328357830442554181224150835371311225996873967317339160098480013885359678573467991341866562022089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822328357830442554181224150835371311225996873967317339160098480013885359678573467991341866562022089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082P01AtanDown ^ 2)) * q11EdgeS000G008082P01AtanH2)) = q11EdgeS000G008082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P01AtanDown ^ 2) 1 4 q11EdgeS000G008082P01AtanH2 q11EdgeS000G008082P01AtanH1 q11EdgeS000G008082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_be7089b3b9c804c2 : q11EdgeS000G008082P01AtanH0 = N3.frac (994148303463553627878320520122252466796648842021664385739223091487132543135512341124694351464976363780026207263599164001877) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G008082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P01AtanH0_exact : hsum (-q11EdgeS000G008082P01AtanDown ^ 2) 0 6 = q11EdgeS000G008082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G008082P01AtanDown = N3.frac (8080898571) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8080898571 : Int) * (8080898571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (65300921714789842041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P01AtanDown ^ 2) = (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) := pow_two q11EdgeS000G008082P01AtanDown
  have hBridge8 : (q11EdgeS000G008082P01AtanDown ^ 2) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P01AtanDown ^ 2)) = N3.frac (-65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P01AtanH0 = N3.frac (994148303463553627878320520122252466796648842021664385739223091487132543135512341124694351464976363780026207263599164001877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_be7089b3b9c804c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P01AtanH1 = N3.frac (822328357830442554181224150835371311225996873967317339160098480013885359678573467991341866562022089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b737c1ec36a45334
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-65300921714789842041 : Int) * (822328357830442554181224150835371311225996873967317339160098480013885359678573467991341866562022089 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-17899599906179139208361098907104820287888217586666700580760781016791340971518807719109547876701322796513945908620947883 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P01AtanDown ^ 2)) * q11EdgeS000G008082P01AtanH1) = N3.frac (-17899599906179139208361098907104820287888217586666700580760781016791340971518807719109547876701322796513945908620947883) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-17899599906179139208361098907104820287888217586666700580760781016791340971518807719109547876701322796513945908620947883 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994148303463553627878320520122252466796648842021664385739223091487132543135512341124694351464976363780026207263599164001877 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082P01AtanDown ^ 2)) * q11EdgeS000G008082P01AtanH1)) = N3.frac (994148303463553627878320520122252466796648842021664385739223091487132543135512341124694351464976363780026207263599164001877) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994148303463553627878320520122252466796648842021664385739223091487132543135512341124694351464976363780026207263599164001877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994148303463553627878320520122252466796648842021664385739223091487132543135512341124694351464976363780026207263599164001877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082P01AtanDown ^ 2)) * q11EdgeS000G008082P01AtanH1)) = q11EdgeS000G008082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P01AtanDown ^ 2) 0 5 q11EdgeS000G008082P01AtanH1 q11EdgeS000G008082P01AtanH0 q11EdgeS000G008082P01AtanH1_exact hBridge33
theorem q11EdgeS000G008082P01AtanP0_exact : (q11EdgeS000G008082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G008082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G008082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8fd4eef919b4ee62 : q11EdgeS000G008082P01AtanP1 = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G008082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P01AtanP1_exact : (q11EdgeS000G008082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G008082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G008082P01AtanP1 = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8fd4eef919b4ee62
  have hBridge2 : q11EdgeS000G008082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082P01AtanDown = N3.frac (8080898571) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8080898571 : Int) * (8080898571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (65300921714789842041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P01AtanDown ^ 2) = (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) := pow_two q11EdgeS000G008082P01AtanDown
  have hBridge10 : (q11EdgeS000G008082P01AtanDown ^ 2) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (65300921714789842041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (65300921714789842041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P01AtanP0 * (q11EdgeS000G008082P01AtanDown ^ 2)) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65300921714789842041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (65300921714789842041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P01AtanP0 * (q11EdgeS000G008082P01AtanDown ^ 2)) = q11EdgeS000G008082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P01AtanDown ^ 2) 0 q11EdgeS000G008082P01AtanP0 q11EdgeS000G008082P01AtanP1 q11EdgeS000G008082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1cc0157a013e6e3c : q11EdgeS000G008082P01AtanP2 = N3.frac (4264210376801111524368157806997731045681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G008082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P01AtanP2_exact : (q11EdgeS000G008082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G008082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G008082P01AtanP2 = N3.frac (4264210376801111524368157806997731045681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1cc0157a013e6e3c
  have hBridge2 : q11EdgeS000G008082P01AtanP1 = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8fd4eef919b4ee62
  have hBridge3 : q11EdgeS000G008082P01AtanDown = N3.frac (8080898571) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8080898571 : Int) * (8080898571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (65300921714789842041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P01AtanDown ^ 2) = (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) := pow_two q11EdgeS000G008082P01AtanDown
  have hBridge10 : (q11EdgeS000G008082P01AtanDown ^ 2) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65300921714789842041 : Int) * (65300921714789842041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4264210376801111524368157806997731045681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P01AtanP1 * (q11EdgeS000G008082P01AtanDown ^ 2)) = N3.frac (4264210376801111524368157806997731045681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4264210376801111524368157806997731045681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4264210376801111524368157806997731045681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P01AtanP1 * (q11EdgeS000G008082P01AtanDown ^ 2)) = q11EdgeS000G008082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P01AtanDown ^ 2) 1 q11EdgeS000G008082P01AtanP1 q11EdgeS000G008082P01AtanP2 q11EdgeS000G008082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c89e2dfa080cdda4 : q11EdgeS000G008082P01AtanP3 = N3.frac (278456867990883878028214245246632323387331510788723745274921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G008082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P01AtanP3_exact : (q11EdgeS000G008082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G008082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G008082P01AtanP3 = N3.frac (278456867990883878028214245246632323387331510788723745274921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c89e2dfa080cdda4
  have hBridge2 : q11EdgeS000G008082P01AtanP2 = N3.frac (4264210376801111524368157806997731045681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1cc0157a013e6e3c
  have hBridge3 : q11EdgeS000G008082P01AtanDown = N3.frac (8080898571) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8080898571 : Int) * (8080898571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (65300921714789842041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P01AtanDown ^ 2) = (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) := pow_two q11EdgeS000G008082P01AtanDown
  have hBridge10 : (q11EdgeS000G008082P01AtanDown ^ 2) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4264210376801111524368157806997731045681 : Int) * (65300921714789842041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (278456867990883878028214245246632323387331510788723745274921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P01AtanP2 * (q11EdgeS000G008082P01AtanDown ^ 2)) = N3.frac (278456867990883878028214245246632323387331510788723745274921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (278456867990883878028214245246632323387331510788723745274921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (278456867990883878028214245246632323387331510788723745274921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P01AtanP2 * (q11EdgeS000G008082P01AtanDown ^ 2)) = q11EdgeS000G008082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P01AtanDown ^ 2) 2 q11EdgeS000G008082P01AtanP2 q11EdgeS000G008082P01AtanP3 q11EdgeS000G008082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8dff834f8f9bf280 : q11EdgeS000G008082P01AtanP4 = N3.frac (18183490137618277525729530403685733766708940908060617638195472711287701708753761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G008082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P01AtanP4_exact : (q11EdgeS000G008082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G008082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G008082P01AtanP4 = N3.frac (18183490137618277525729530403685733766708940908060617638195472711287701708753761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8dff834f8f9bf280
  have hBridge2 : q11EdgeS000G008082P01AtanP3 = N3.frac (278456867990883878028214245246632323387331510788723745274921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c89e2dfa080cdda4
  have hBridge3 : q11EdgeS000G008082P01AtanDown = N3.frac (8080898571) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8080898571 : Int) * (8080898571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (65300921714789842041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P01AtanDown ^ 2) = (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) := pow_two q11EdgeS000G008082P01AtanDown
  have hBridge10 : (q11EdgeS000G008082P01AtanDown ^ 2) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (278456867990883878028214245246632323387331510788723745274921 : Int) * (65300921714789842041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (18183490137618277525729530403685733766708940908060617638195472711287701708753761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P01AtanP3 * (q11EdgeS000G008082P01AtanDown ^ 2)) = N3.frac (18183490137618277525729530403685733766708940908060617638195472711287701708753761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18183490137618277525729530403685733766708940908060617638195472711287701708753761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (18183490137618277525729530403685733766708940908060617638195472711287701708753761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P01AtanP3 * (q11EdgeS000G008082P01AtanDown ^ 2)) = q11EdgeS000G008082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P01AtanDown ^ 2) 3 q11EdgeS000G008082P01AtanP3 q11EdgeS000G008082P01AtanP4 q11EdgeS000G008082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ed762df9ada6cd2f : q11EdgeS000G008082P01AtanP5 = N3.frac (1187398665978264312085989476828891560066525583541998471698061131336094445137556657619907612154666201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G008082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P01AtanP5_exact : (q11EdgeS000G008082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G008082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G008082P01AtanP5 = N3.frac (1187398665978264312085989476828891560066525583541998471698061131336094445137556657619907612154666201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed762df9ada6cd2f
  have hBridge2 : q11EdgeS000G008082P01AtanP4 = N3.frac (18183490137618277525729530403685733766708940908060617638195472711287701708753761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8dff834f8f9bf280
  have hBridge3 : q11EdgeS000G008082P01AtanDown = N3.frac (8080898571) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8080898571 : Int) * (8080898571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (65300921714789842041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P01AtanDown ^ 2) = (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) := pow_two q11EdgeS000G008082P01AtanDown
  have hBridge10 : (q11EdgeS000G008082P01AtanDown ^ 2) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18183490137618277525729530403685733766708940908060617638195472711287701708753761 : Int) * (65300921714789842041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1187398665978264312085989476828891560066525583541998471698061131336094445137556657619907612154666201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P01AtanP4 * (q11EdgeS000G008082P01AtanDown ^ 2)) = N3.frac (1187398665978264312085989476828891560066525583541998471698061131336094445137556657619907612154666201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1187398665978264312085989476828891560066525583541998471698061131336094445137556657619907612154666201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1187398665978264312085989476828891560066525583541998471698061131336094445137556657619907612154666201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P01AtanP4 * (q11EdgeS000G008082P01AtanDown ^ 2)) = q11EdgeS000G008082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P01AtanDown ^ 2) 4 q11EdgeS000G008082P01AtanP4 q11EdgeS000G008082P01AtanP5 q11EdgeS000G008082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c2fb453b534639d9 : q11EdgeS000G008082P01AtanP6 = N3.frac (77538227331292530454944212408526723633182569680424827694146262665069452924155125153993298825432178481918466473871556241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G008082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P01AtanP6_exact : (q11EdgeS000G008082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G008082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G008082P01AtanP6 = N3.frac (77538227331292530454944212408526723633182569680424827694146262665069452924155125153993298825432178481918466473871556241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c2fb453b534639d9
  have hBridge2 : q11EdgeS000G008082P01AtanP5 = N3.frac (1187398665978264312085989476828891560066525583541998471698061131336094445137556657619907612154666201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed762df9ada6cd2f
  have hBridge3 : q11EdgeS000G008082P01AtanDown = N3.frac (8080898571) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8080898571 : Int) * (8080898571 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (65300921714789842041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P01AtanDown ^ 2) = (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanDown) := pow_two q11EdgeS000G008082P01AtanDown
  have hBridge10 : (q11EdgeS000G008082P01AtanDown ^ 2) = N3.frac (65300921714789842041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1187398665978264312085989476828891560066525583541998471698061131336094445137556657619907612154666201 : Int) * (65300921714789842041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (77538227331292530454944212408526723633182569680424827694146262665069452924155125153993298825432178481918466473871556241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P01AtanP5 * (q11EdgeS000G008082P01AtanDown ^ 2)) = N3.frac (77538227331292530454944212408526723633182569680424827694146262665069452924155125153993298825432178481918466473871556241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77538227331292530454944212408526723633182569680424827694146262665069452924155125153993298825432178481918466473871556241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (77538227331292530454944212408526723633182569680424827694146262665069452924155125153993298825432178481918466473871556241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P01AtanP5 * (q11EdgeS000G008082P01AtanDown ^ 2)) = q11EdgeS000G008082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P01AtanDown ^ 2) 5 q11EdgeS000G008082P01AtanP5 q11EdgeS000G008082P01AtanP6 q11EdgeS000G008082P01AtanP5_exact hBridge19
def q11EdgeS000G008082P01AtanSeries : QI := ⟨((126256526419705071574041124210169582539191853179033590931912717398669410766921759162498823664848736476069249569528977188640293724061070125681411538820785806661 : Rat) / (5005 * 2 ^ 520)), ((126256526435329423068372665810699960512579164300281477407274631310196147094589490640933525050616671709830857009391475613851303426655738745715701509169902478011 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G008082P01AtanShifted : QI := ⟨((126256526419705071574041124210169582539191853179033590931912717398669410766921759162498823664848736476069249569528977188640293724061070125681411538820785806661 : Rat) / (5005 * 2 ^ 520)), ((126256526435329423068372665810699960512579164300281477407274631310196147094589490640933525050616671709830857009391475613851303426655738745715701509169902478011 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G008082P01AtanPositive : QI := ⟨((512289025168321345606524152813020453726703128696679655556089445173345982714361554855958756715346486302135168037182966407602825943542350701278159108649258750067582515993218673 : Rat) / (95462799072265625 * 2 ^ 520)), ((512289025168619356462775436884426143577168871663708346258650742077043375087689114432212529650604037620989407213811822085100011265328860651081011335768620077754938177938420111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G008082P01AtanValue : QI := ⟨((429757018275 : Rat) / 274877906944), ((859514036551 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_892697cb228d75c2 : q11EdgeS000G008082P01AtanSeries.lo = N3.frac (126256526419705071574041124210169582539191853179033590931912717398669410766921759162498823664848736476069249569528977188640293724061070125681411538820785806661) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e32a140a3a336ed : q11EdgeS000G008082P01AtanSeries.hi = N3.frac (126256526435329423068372665810699960512579164300281477407274631310196147094589490640933525050616671709830857009391475613851303426655738745715701509169902478011) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P01AtanSeries_exact : atser q11EdgeS000G008082P01AtanRatio = q11EdgeS000G008082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G008082P01AtanRatio q11EdgeS000G008082P01AtanDown q11EdgeS000G008082P01AtanUp q11EdgeS000G008082P01AtanH0 q11EdgeS000G008082P01AtanP6 q11EdgeS000G008082P01AtanSeries
    q11EdgeS000G008082P01AtanDown_exact q11EdgeS000G008082P01AtanUp_exact q11EdgeS000G008082P01AtanH0_exact q11EdgeS000G008082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P01AtanDown = N3.frac (8080898571) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G008082P01AtanUp = N3.frac (2020224643) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G008082P01AtanH0 = N3.frac (994148303463553627878320520122252466796648842021664385739223091487132543135512341124694351464976363780026207263599164001877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_be7089b3b9c804c2
  have hBridge7 : q11EdgeS000G008082P01AtanP6 = N3.frac (77538227331292530454944212408526723633182569680424827694146262665069452924155125153993298825432178481918466473871556241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c2fb453b534639d9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (8080898571 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8080898571 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G008082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (8080898571 : Int) * (994148303463553627878320520122252466796648842021664385739223091487132543135512341124694351464976363780026207263599164001877 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (8033611604820704862103786052935886704238264575081672485761680658648571632711357536747407117565099254618789936618968304699562490617767 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanH0) = N3.frac (8033611604820704862103786052935886704238264575081672485761680658648571632711357536747407117565099254618789936618968304699562490617767) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8080898571 : Int) * (77538227331292530454944212408526723633182569680424827694146262665069452924155125153993298825432178481918466473871556241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (626578550439314952936332665936784069222696955512652916786547759035150393750556922239230603422010869551951885067220067665443031611 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanP6) = N3.frac (626578550439314952936332665936784069222696955512652916786547759035150393750556922239230603422010869551951885067220067665443031611) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (626578550439314952936332665936784069222696955512652916786547759035150393750556922239230603422010869551951885067220067665443031611 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (626578550439314952936332665936784069222696955512652916786547759035150393750556922239230603422010869551951885067220067665443031611 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanP6) / (13 : Rat)) = N3.frac (626578550439314952936332665936784069222696955512652916786547759035150393750556922239230603422010869551951885067220067665443031611) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((8033611604820704862103786052935886704238264575081672485761680658648571632711357536747407117565099254618789936618968304699562490617767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (626578550439314952936332665936784069222696955512652916786547759035150393750556922239230603422010869551951885067220067665443031611 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (126256526419705071574041124210169582539191853179033590931912717398669410766921759162498823664848736476069249569528977188640293724061070125681411538820785806661 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanH0) - ((q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanP6) / (13 : Rat))) = N3.frac (126256526419705071574041124210169582539191853179033590931912717398669410766921759162498823664848736476069249569528977188640293724061070125681411538820785806661) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((8033611604820704862103786052935886704238264575081672485761680658648571632711357536747407117565099254618789936618968304699562490617767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (626578550439314952936332665936784069222696955512652916786547759035150393750556922239230603422010869551951885067220067665443031611 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (126256526419705071574041124692635066377464366940009743703236450700146066511664505088140598121914539663998079693736541823588663279064021627440863641211920147131 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanH0) + ((q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanP6) / (13 : Rat))) = N3.frac (126256526419705071574041124692635066377464366940009743703236450700146066511664505088140598121914539663998079693736541823588663279064021627440863641211920147131) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2020224643 : Int) * 1099511627776 - (8080898571 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G008082P01AtanUp - q11EdgeS000G008082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((126256526419705071574041124692635066377464366940009743703236450700146066511664505088140598121914539663998079693736541823588663279064021627440863641211920147131 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (126256526435329423068372665810699960512579164300281477407274631310196147094589490640933525050616671709830857009391475613851303426655738745715701509169902478011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanH0) + ((q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G008082P01AtanUp - q11EdgeS000G008082P01AtanDown)) = N3.frac (126256526435329423068372665810699960512579164300281477407274631310196147094589490640933525050616671709830857009391475613851303426655738745715701509169902478011) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G008082P01AtanSeries.lo = N3.frac (126256526419705071574041124210169582539191853179033590931912717398669410766921759162498823664848736476069249569528977188640293724061070125681411538820785806661) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_892697cb228d75c2
  have hBridge52 : q11EdgeS000G008082P01AtanSeries.hi = N3.frac (126256526435329423068372665810699960512579164300281477407274631310196147094589490640933525050616671709830857009391475613851303426655738745715701509169902478011) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e32a140a3a336ed
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (126256526419705071574041124210169582539191853179033590931912717398669410766921759162498823664848736476069249569528977188640293724061070125681411538820785806661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (126256526419705071574041124210169582539191853179033590931912717398669410766921759162498823664848736476069249569528977188640293724061070125681411538820785806661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanH0) - ((q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanP6) / (13 : Rat))) = q11EdgeS000G008082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (126256526435329423068372665810699960512579164300281477407274631310196147094589490640933525050616671709830857009391475613851303426655738745715701509169902478011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (126256526435329423068372665810699960512579164300281477407274631310196147094589490640933525050616671709830857009391475613851303426655738745715701509169902478011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanH0) + ((q11EdgeS000G008082P01AtanDown * q11EdgeS000G008082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G008082P01AtanUp - q11EdgeS000G008082P01AtanDown)) = q11EdgeS000G008082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1e058d8bf76fa234 : q11EdgeS000G008082P01AtanShifted.lo = N3.frac (126256526419705071574041124210169582539191853179033590931912717398669410766921759162498823664848736476069249569528977188640293724061070125681411538820785806661) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd35bd2145e246ef : q11EdgeS000G008082P01AtanShifted.hi = N3.frac (126256526435329423068372665810699960512579164300281477407274631310196147094589490640933525050616671709830857009391475613851303426655738745715701509169902478011) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P01AtanShifted_exact : atanS q11EdgeS000G008082P01AtanReduced = q11EdgeS000G008082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G008082P01AtanReduced q11EdgeS000G008082P01AtanRatio q11EdgeS000G008082P01AtanIndex q11EdgeS000G008082P01AtanSeries q11EdgeS000G008082P01AtanShifted
    q11EdgeS000G008082P01AtanIndex_exact q11EdgeS000G008082P01AtanRatio_exact q11EdgeS000G008082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P01AtanSeries.lo = N3.frac (126256526419705071574041124210169582539191853179033590931912717398669410766921759162498823664848736476069249569528977188640293724061070125681411538820785806661) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_892697cb228d75c2
  have hBridge5 : q11EdgeS000G008082P01AtanSeries.hi = N3.frac (126256526435329423068372665810699960512579164300281477407274631310196147094589490640933525050616671709830857009391475613851303426655738745715701509169902478011) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e32a140a3a336ed
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (126256526419705071574041124210169582539191853179033590931912717398669410766921759162498823664848736476069249569528977188640293724061070125681411538820785806661 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (126256526419705071574041124210169582539191853179033590931912717398669410766921759162498823664848736476069249569528977188640293724061070125681411538820785806661 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G008082P01AtanSeries.lo) = N3.frac (126256526419705071574041124210169582539191853179033590931912717398669410766921759162498823664848736476069249569528977188640293724061070125681411538820785806661) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (126256526435329423068372665810699960512579164300281477407274631310196147094589490640933525050616671709830857009391475613851303426655738745715701509169902478011 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (126256526435329423068372665810699960512579164300281477407274631310196147094589490640933525050616671709830857009391475613851303426655738745715701509169902478011 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G008082P01AtanSeries.hi) = N3.frac (126256526435329423068372665810699960512579164300281477407274631310196147094589490640933525050616671709830857009391475613851303426655738745715701509169902478011) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G008082P01AtanShifted.lo = N3.frac (126256526419705071574041124210169582539191853179033590931912717398669410766921759162498823664848736476069249569528977188640293724061070125681411538820785806661) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e058d8bf76fa234
  have hBridge17 : q11EdgeS000G008082P01AtanShifted.hi = N3.frac (126256526435329423068372665810699960512579164300281477407274631310196147094589490640933525050616671709830857009391475613851303426655738745715701509169902478011) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd35bd2145e246ef
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (126256526419705071574041124210169582539191853179033590931912717398669410766921759162498823664848736476069249569528977188640293724061070125681411538820785806661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (126256526419705071574041124210169582539191853179033590931912717398669410766921759162498823664848736476069249569528977188640293724061070125681411538820785806661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G008082P01AtanSeries.lo) = q11EdgeS000G008082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (126256526435329423068372665810699960512579164300281477407274631310196147094589490640933525050616671709830857009391475613851303426655738745715701509169902478011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (126256526435329423068372665810699960512579164300281477407274631310196147094589490640933525050616671709830857009391475613851303426655738745715701509169902478011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G008082P01AtanSeries.hi) = q11EdgeS000G008082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G008082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_03eb0b6af5da867d : q11EdgeS000G008082P01AtanPositive.lo = N3.frac (512289025168321345606524152813020453726703128696679655556089445173345982714361554855958756715346486302135168037182966407602825943542350701278159108649258750067582515993218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d69abe648ab68fc : q11EdgeS000G008082P01AtanPositive.hi = N3.frac (512289025168619356462775436884426143577168871663708346258650742077043375087689114432212529650604037620989407213811822085100011265328860651081011335768620077754938177938420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P01AtanPositive_exact : atanP q11EdgeS000G008082P01AtanMagnitude = q11EdgeS000G008082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G008082P01AtanMagnitude q11EdgeS000G008082P01AtanReduced q11EdgeS000G008082P01AtanShifted q11EdgeS000G008082P01AtanPositive
    q11EdgeS000G008082P01AtanReduced_exact q11EdgeS000G008082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P01AtanMagnitude = N3.frac (5078444192216909314127) (37324200475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37324200475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37324200474999999999 rfl
  have hInt7 : (1 : Int) * 37324200475000000000 < (5078444192216909314127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5041119991741909314126 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G008082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G008082P01AtanShifted.lo = N3.frac (126256526419705071574041124210169582539191853179033590931912717398669410766921759162498823664848736476069249569528977188640293724061070125681411538820785806661) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e058d8bf76fa234
  have hBridge24 : q11EdgeS000G008082P01AtanShifted.hi = N3.frac (126256526435329423068372665810699960512579164300281477407274631310196147094589490640933525050616671709830857009391475613851303426655738745715701509169902478011) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd35bd2145e246ef
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (126256526435329423068372665810699960512579164300281477407274631310196147094589490640933525050616671709830857009391475613851303426655738745715701509169902478011 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512289025168321345606524152813020453726703128696679655556089445173345982714361554855958756715346486302135168037182966407602825943542350701278159108649258750067582515993218673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082P01AtanShifted.hi) = N3.frac (512289025168321345606524152813020453726703128696679655556089445173345982714361554855958756715346486302135168037182966407602825943542350701278159108649258750067582515993218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (126256526419705071574041124210169582539191853179033590931912717398669410766921759162498823664848736476069249569528977188640293724061070125681411538820785806661 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512289025168619356462775436884426143577168871663708346258650742077043375087689114432212529650604037620989407213811822085100011265328860651081011335768620077754938177938420111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082P01AtanShifted.lo) = N3.frac (512289025168619356462775436884426143577168871663708346258650742077043375087689114432212529650604037620989407213811822085100011265328860651081011335768620077754938177938420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G008082P01AtanPositive.lo = N3.frac (512289025168321345606524152813020453726703128696679655556089445173345982714361554855958756715346486302135168037182966407602825943542350701278159108649258750067582515993218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03eb0b6af5da867d
  have hBridge46 : q11EdgeS000G008082P01AtanPositive.hi = N3.frac (512289025168619356462775436884426143577168871663708346258650742077043375087689114432212529650604037620989407213811822085100011265328860651081011335768620077754938177938420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d69abe648ab68fc
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (512289025168321345606524152813020453726703128696679655556089445173345982714361554855958756715346486302135168037182966407602825943542350701278159108649258750067582515993218673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512289025168321345606524152813020453726703128696679655556089445173345982714361554855958756715346486302135168037182966407602825943542350701278159108649258750067582515993218673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082P01AtanShifted.hi) = q11EdgeS000G008082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (512289025168619356462775436884426143577168871663708346258650742077043375087689114432212529650604037620989407213811822085100011265328860651081011335768620077754938177938420111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512289025168619356462775436884426143577168871663708346258650742077043375087689114432212529650604037620989407213811822085100011265328860651081011335768620077754938177938420111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082P01AtanShifted.lo) = q11EdgeS000G008082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G008082P01AtanValue_exact : atanI q11EdgeS000G008082P01AtanArgument = q11EdgeS000G008082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G008082P01AtanArgument q11EdgeS000G008082P01AtanMagnitude q11EdgeS000G008082P01AtanPositive q11EdgeS000G008082P01AtanValue
    q11EdgeS000G008082P01AtanMagnitude_exact q11EdgeS000G008082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P01AtanArgument = N3.frac (5078444192216909314127) (37324200475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37324200475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37324200474999999999 rfl
  have hInt7 : (0 : Int) * 37324200475000000000 ≤ (5078444192216909314127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078444192216909314127 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G008082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082P01AtanPositive.lo = N3.frac (512289025168321345606524152813020453726703128696679655556089445173345982714361554855958756715346486302135168037182966407602825943542350701278159108649258750067582515993218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03eb0b6af5da867d
  have hBridge10 : q11EdgeS000G008082P01AtanPositive.hi = N3.frac (512289025168619356462775436884426143577168871663708346258650742077043375087689114432212529650604037620989407213811822085100011265328860651081011335768620077754938177938420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d69abe648ab68fc
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1719028073100 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (512289025168321345606524152813020453726703128696679655556089445173345982714361554855958756715346486302135168037182966407602825943542350701278159108649258750067582515993218673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 147460483602321237059160995459248677996965864038565866667962413807159700119372787202188373617656463456311146869171578061746026870467466552823876472920242168901416527748661248 rfl
  have hInt13 : (512289025168321345606524152813020453726703128696679655556089445173345982714361554855958756715346486302135168037182966407602825943542350701278159108649258750067582515993218673 : Int) * 1099511627776 < ((1719028073100 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 180205916248082564129159293193193997139920004770344918759315052139263292900735135741626962624166542674492610211997185046276620509775661291814309138776295431098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G008082P01AtanPositive.lo) = N3.frac (1719028073100) 1099511627776 := root129_rdn_cert (1719028073100 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1719028073102 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (512289025168619356462775436884426143577168871663708346258650742077043375087689114432212529650604037620989407213811822085100011265328860651081011335768620077754938177938420111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 147460485403686330512291370760597084263019607696863692242633549184689622427667540364896749765113573698730471965112341769543290755978441235781515712252666047319828135344603135 rfl
  have hInt17 : (512289025168619356462775436884426143577168871663708346258650742077043375087689114432212529650604037620989407213811822085100011265328860651081011335768620077754938177938420111 : Int) * 1099511627776 ≤ (1719028073102 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 180205914446717470676028917891845590873866261112047093184643916761733370592440382578918586476709432432073285116056421338479356624264686608856669899443871552680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G008082P01AtanPositive.hi) = N3.frac (1719028073102) 1099511627776 := root129_rup_cert (1719028073102 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G008082P01AtanValue.lo = N3.frac (429757018275) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G008082P01AtanValue.hi = N3.frac (859514036551) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719028073100 : Int) * 274877906944 = (429757018275 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G008082P01AtanPositive.lo) = q11EdgeS000G008082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719028073102 : Int) * 549755813888 = (859514036551 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G008082P01AtanPositive.hi) = q11EdgeS000G008082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G008082P01 : EV := ⟨⟨((-312468552291 : Rat) / 549755813888), ((-624937104579 : Rat) / 1099511627776)⟩, ⟨((1558444978361 : Rat) / 2199023255552), ((1558444978363 : Rat) / 2199023255552)⟩, ⟨((429757018275 : Rat) / 274877906944), ((859514036551 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G008082P01AtU_exact : edge q11EdgeS000G008082P01U q11EdgeS000G008082Y = q11EdgeS000G008082P01 := by
  refine q11Edge082_exact q11EdgeS000G008082P01U q11EdgeS000G008082Y q11EdgeS000G008082P01LogArgument q11EdgeS000G008082P01AtanArgument q11EdgeS000G008082P01LogValue q11EdgeS000G008082P01AtanValue q11EdgeS000G008082P01
    q11EdgeS000G008082P01LogArgument_exact q11EdgeS000G008082P01AtanArgument_exact q11EdgeS000G008082P01LogValue_exact q11EdgeS000G008082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P01U = N3.frac (5078444192216909314127) (2500106260059197802500) := rfl
  have hBridge5 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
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
  have hInt17 : 0 < (2500106260059197802500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500106260059197802499 rfl
  have hInt18 : (0 : Int) * 2500106260059197802500 ≤ (5078444192216909314127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078444192216909314127 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G008082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000042504023679121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000042504023679120 rfl
  have hInt22 : (0 : Int) * 1000042504023679121 ≤ (14929680190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14929680190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G008082P01LogValue.lo = N3.frac (1558444978361) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G008082P01LogValue.hi = N3.frac (1558444978363) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1558444978361 : Int) * (2199023255552 : Int) = (1558444978361 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P01LogValue.lo) = N3.frac (1558444978361) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1558444978363 : Int) * (2199023255552 : Int) = (1558444978363 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P01LogValue.hi) = N3.frac (1558444978363) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G008082P01AtanValue.lo = N3.frac (429757018275) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G008082P01AtanValue.hi = N3.frac (859514036551) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1558444978361 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640578277191 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P01LogValue.lo) - (1 : Rat)) = N3.frac (-640578277191) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500106260059197802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5078444192216909314127 : Int) * (-640578277191 : Int) * (5497791807221312299895074324480000 : Int) = (-3253141031460947419422155098177257 : Int) * 2500106260059197802500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3253141031460947419422155098177257) (5497791807221312299895074324480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147574924695825117146513408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14929680190000000 : Int) * (429757018275 : Int) * (2147574924695825117146513408 : Int) = (50126053455107308376953125 : Int) * 1000042504023679121 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G008082Y * q11EdgeS000G008082P01AtanValue.lo) = N3.frac (50126053455107308376953125) (2147574924695825117146513408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147574924695825117146513408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3253141031460947419422155098177257 : Int) * 2147574924695825117146513408 + (50126053455107308376953125 : Int) * 5497791807221312299895074324480000) * (5497791807221312299895074324480000 : Int) = (-3124818334615872709977155098177257 : Int) * 5497791807221312299895074324480000 * 2147574924695825117146513408 := rfl
  have hBridge57 : ((q11EdgeS000G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P01AtanValue.lo)) = N3.frac (-3124818334615872709977155098177257) (5497791807221312299895074324480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1558444978363 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640578277189 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P01LogValue.hi) - (1 : Rat)) = N3.frac (-640578277189) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500106260059197802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5078444192216909314127 : Int) * (-640578277189 : Int) * (5497791807221312299895074324480000 : Int) = (-3253141031450790531037721279549003 : Int) * 2500106260059197802500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3253141031450790531037721279549003) (5497791807221312299895074324480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295149849391650234293026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14929680190000000 : Int) * (859514036551 : Int) * (4295149849391650234293026816 : Int) = (100252106910331254880390625 : Int) * 1000042504023679121 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G008082Y * q11EdgeS000G008082P01AtanValue.hi) = N3.frac (100252106910331254880390625) (4295149849391650234293026816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295149849391650234293026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5497791807221312299895074324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3253141031450790531037721279549003 : Int) * 4295149849391650234293026816 + (100252106910331254880390625 : Int) * 5497791807221312299895074324480000) * (5497791807221312299895074324480000 : Int) = (-3124818334605566524790821279549003 : Int) * 5497791807221312299895074324480000 * 4295149849391650234293026816 := rfl
  have hBridge77 : ((q11EdgeS000G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P01AtanValue.hi)) = N3.frac (-3124818334605566524790821279549003) (5497791807221312299895074324480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497791807221312299895074324480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-624937104582 : Int) * 5497791807221312299895074324480000 ≤ (-3124818334615872709977155098177257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1740376545012852973727828114669568 rfl
  have hInt80 : (-3124818334615872709977155098177257 : Int) * 1099511627776 < ((-624937104582 : Int)+1) * 5497791807221312299895074324480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3757415262208459326167246209810431 rfl
  have hBridge81 : (rdn ((q11EdgeS000G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P01AtanValue.lo))) = N3.frac (-624937104582) 1099511627776 := root129_rdn_cert (-624937104582 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5497791807221312299895074324480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-624937104579 : Int)-1) * 5497791807221312299895074324480000 < (-3124818334605566524790821279549003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2076563380957023163607186430492671 rfl
  have hInt84 : (-3124818334605566524790821279549003 : Int) * 1099511627776 ≤ (-624937104579 : Int) * 5497791807221312299895074324480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3421228426264289136287887893987328 rfl
  have hBridge85 : (rup ((q11EdgeS000G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P01AtanValue.hi))) = N3.frac (-624937104579) 1099511627776 := root129_rup_cert (-624937104579 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G008082P01.g.lo = N3.frac (-312468552291) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-624937104582 : Int) * 549755813888 = (-312468552291 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P01AtanValue.lo))) = q11EdgeS000G008082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G008082P01.g.hi = N3.frac (-624937104579) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-624937104579 : Int) * 1099511627776 = (-624937104579 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P01AtanValue.hi))) = q11EdgeS000G008082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G008082P01.l.lo = N3.frac (1558444978361) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1558444978361 : Int) * 2199023255552 = (1558444978361 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P01LogValue.lo) = q11EdgeS000G008082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G008082P01.l.hi = N3.frac (1558444978363) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1558444978363 : Int) * 2199023255552 = (1558444978363 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P01LogValue.hi) = q11EdgeS000G008082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G008082P01.a.lo = N3.frac (429757018275) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (429757018275 : Int) * 274877906944 = (429757018275 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G008082P01AtanValue.lo = q11EdgeS000G008082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G008082P01.a.hi = N3.frac (859514036551) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (859514036551 : Int) * 549755813888 = (859514036551 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G008082P01AtanValue.hi = q11EdgeS000G008082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G008082P01_exact : edge (q11EdgeS000G008082X - pinnedEdge 1) q11EdgeS000G008082Y = q11EdgeS000G008082P01 := by
  rw [q11EdgeS000G008082P01U_exact]
  exact q11EdgeS000G008082P01AtU_exact

end Li2Lean.P0.Q11Data
end
