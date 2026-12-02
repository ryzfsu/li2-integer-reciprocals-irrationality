/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G004.Coordinates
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
def q11EdgeS004G004082F04U : Rat := ((2264852837803696437749 : Rat) / 337007526277920005000)
def q11EdgeS004G004082F04LogArgument : Rat := ((5169720851455594477085067301876432232187001 : Rat) / 113574072767962942699154789179200025000000)
def q11EdgeS004G004082F04AtanArgument : Rat := ((2264852837803696437749 : Rat) / 200405774737500000000)
theorem q11EdgeS004G004082F04U_exact : q11EdgeS004G004082X + frequencyEdge 4 = q11EdgeS004G004082F04U := by
  have hBridge1 : q11EdgeS004G004082X = N3.frac (748318969553056415249) (337007526277920005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748318969553056415249 : Int) * 2 + (9 : Int) * 337007526277920005000) * (337007526277920005000 : Int) = (2264852837803696437749 : Int) * 337007526277920005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G004082X + frequencyEdge 4) = N3.frac (2264852837803696437749) (337007526277920005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G004082F04U = N3.frac (2264852837803696437749) (337007526277920005000) := rfl
  have hInt9 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2264852837803696437749 : Int) * 337007526277920005000 = (2264852837803696437749 : Int) * 337007526277920005000 := rfl
  have hBridge12 : (q11EdgeS004G004082X + frequencyEdge 4) = q11EdgeS004G004082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G004082F04LogArgument_exact : q11EdgeS004G004082F04U ^ 2 + q11EdgeS004G004082Y ^ 2 = q11EdgeS004G004082F04LogArgument := by
  have hBridge1 : q11EdgeS004G004082F04U = N3.frac (2264852837803696437749) (337007526277920005000) := rfl
  have hInt2 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2264852837803696437749 : Int) * (2264852837803696437749 : Int) * (113574072767962942699154789179200025000000 : Int) = (5129558376907456883891161051876432232187001 : Int) * 337007526277920005000 * 337007526277920005000 := rfl
  have hBridge6 : (q11EdgeS004G004082F04U * q11EdgeS004G004082F04U) = N3.frac (5129558376907456883891161051876432232187001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F04U ^ 2) = (q11EdgeS004G004082F04U * q11EdgeS004G004082F04U) := pow_two q11EdgeS004G004082F04U
  have hBridge8 : (q11EdgeS004G004082F04U ^ 2) = N3.frac (5129558376907456883891161051876432232187001) (113574072767962942699154789179200025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt10 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4542962910718517707966191567168001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40081154947500000 : Int) * (40081154947500000 : Int) * (4542962910718517707966191567168001 : Int) = (1606498981925503727756250000000000 : Int) * 67401505255584001 * 67401505255584001 := rfl
  have hBridge14 : (q11EdgeS004G004082Y * q11EdgeS004G004082Y) = N3.frac (1606498981925503727756250000000000) (4542962910718517707966191567168001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G004082Y ^ 2) = (q11EdgeS004G004082Y * q11EdgeS004G004082Y) := pow_two q11EdgeS004G004082Y
  have hBridge16 : (q11EdgeS004G004082Y ^ 2) = N3.frac (1606498981925503727756250000000000) (4542962910718517707966191567168001) := hBridge15.trans hBridge14
  have hInt17 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4542962910718517707966191567168001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5129558376907456883891161051876432232187001 : Int) * 4542962910718517707966191567168001 + (1606498981925503727756250000000000 : Int) * 113574072767962942699154789179200025000000) * (113574072767962942699154789179200025000000 : Int) = (5169720851455594477085067301876432232187001 : Int) * 113574072767962942699154789179200025000000 * 4542962910718517707966191567168001 := rfl
  have hBridge21 : ((q11EdgeS004G004082F04U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = N3.frac (5169720851455594477085067301876432232187001) (113574072767962942699154789179200025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G004082F04LogArgument = N3.frac (5169720851455594477085067301876432232187001) (113574072767962942699154789179200025000000) := rfl
  have hInt23 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5169720851455594477085067301876432232187001 : Int) * 113574072767962942699154789179200025000000 = (5169720851455594477085067301876432232187001 : Int) * 113574072767962942699154789179200025000000 := rfl
  have hBridge26 : ((q11EdgeS004G004082F04U ^ 2) + (q11EdgeS004G004082Y ^ 2)) = q11EdgeS004G004082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G004082F04AtanArgument_exact : q11EdgeS004G004082F04U / q11EdgeS004G004082Y = q11EdgeS004G004082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G004082F04U = N3.frac (2264852837803696437749) (337007526277920005000) := rfl
  have hBridge2 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
  have hInt3 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40081154947500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2264852837803696437749 : Int) * 67401505255584001 * (200405774737500000000 : Int) = (2264852837803696437749 : Int) * 337007526277920005000 * (40081154947500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G004082F04U / q11EdgeS004G004082Y) = N3.frac (2264852837803696437749) (200405774737500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G004082F04AtanArgument = N3.frac (2264852837803696437749) (200405774737500000000) := rfl
  have hInt10 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2264852837803696437749 : Int) * 200405774737500000000 = (2264852837803696437749 : Int) * 200405774737500000000 := rfl
  have hBridge13 : (q11EdgeS004G004082F04U / q11EdgeS004G004082Y) = q11EdgeS004G004082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G004082F04LogK : Int := 6
def q11EdgeS004G004082F04LogDown : Rat := ((782001787743 : Rat) / 1099511627776)
def q11EdgeS004G004082F04LogUp : Rat := ((24437555867 : Rat) / 34359738368)
def q11EdgeS004G004082F04LogY : Rat := ((-317509840033 : Rat) / 1881513415519)
theorem q11EdgeS004G004082F04LogK_exact : logRed q11EdgeS004G004082F04LogArgument = q11EdgeS004G004082F04LogK := by
  have hBridge1 : q11EdgeS004G004082F04LogArgument = N3.frac (5169720851455594477085067301876432232187001) (113574072767962942699154789179200025000000) := rfl
  have hInt2 : (113574072767962942699154789179200025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-31657575020542117730567914197314088186999 : Int) * 5169720851455594477085067301876432232187001 + (1441005166950233035907096185001441207086273 : Int) * 113574072767962942699154789179200025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G004082F04LogArgument.num = (5169720851455594477085067301876432232187001 : Int) ∧ q11EdgeS004G004082F04LogArgument.den = (113574072767962942699154789179200025000000 : Nat) := N3.canonical hInt2 (-31657575020542117730567914197314088186999) (1441005166950233035907096185001441207086273) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5169720851455594477085067301876432232187001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5169720851455594477085067301876432232187001 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5169720851455594477085067301876432232187001 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 113574072767962942699154789179200025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (113574072767962942699154789179200025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 113574072767962942699154789179200025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3634370328574814166372953253734400800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5169720851455594477085067301876432232187001 : Int) * 1 * (3634370328574814166372953253734400800000000 : Int) = (5169720851455594477085067301876432232187001 : Int) * 113574072767962942699154789179200025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G004082F04LogArgument / pow2z (5 : Int)) = N3.frac (5169720851455594477085067301876432232187001) (3634370328574814166372953253734400800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (3634370328574814166372953253734400800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3634370328574814166372953253734400799999999 rfl
  have hInt41 : (4 : Int) * 3634370328574814166372953253734400800000000 < (5169720851455594477085067301876432232187001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 971681240067526765763388890691693496561002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G004082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G004082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G004082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5169720851455594477085067301876432232187001 : Int) - (Nat.log2 113574072767962942699154789179200025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G004082F04LogArgument (5) he hBridge42
theorem q11EdgeS004G004082F04LogDown_exact : rdn (q11EdgeS004G004082F04LogArgument / pow2z q11EdgeS004G004082F04LogK) = q11EdgeS004G004082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G004082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G004082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F04LogArgument = N3.frac (5169720851455594477085067301876432232187001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7268740657149628332745906507468801600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5169720851455594477085067301876432232187001 : Int) * 1 * (7268740657149628332745906507468801600000000 : Int) = (5169720851455594477085067301876432232187001 : Int) * 113574072767962942699154789179200025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F04LogArgument / pow2z q11EdgeS004G004082F04LogK) = N3.frac (5169720851455594477085067301876432232187001) (7268740657149628332745906507468801600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7268740657149628332745906507468801600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (782001787743 : Int) * 7268740657149628332745906507468801600000000 ≤ (5169720851455594477085067301876432232187001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231391626254523702928149825503861137739776 rfl
  have hInt18 : (5169720851455594477085067301876432232187001 : Int) * 1099511627776 < ((782001787743 : Int)+1) * 7268740657149628332745906507468801600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7037349030895104629817756681964940462260223 rfl
  have hBridge19 : (rdn (q11EdgeS004G004082F04LogArgument / pow2z q11EdgeS004G004082F04LogK)) = N3.frac (782001787743) 1099511627776 := root129_rdn_cert (782001787743 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082F04LogDown = N3.frac (782001787743) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (782001787743 : Int) * 1099511627776 = (782001787743 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G004082F04LogArgument / pow2z q11EdgeS004G004082F04LogK)) = q11EdgeS004G004082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082F04LogUp_exact : rup (q11EdgeS004G004082F04LogArgument / pow2z q11EdgeS004G004082F04LogK) = q11EdgeS004G004082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G004082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G004082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G004082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F04LogArgument = N3.frac (5169720851455594477085067301876432232187001) (113574072767962942699154789179200025000000) := rfl
  have hInt10 : (113574072767962942699154789179200025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7268740657149628332745906507468801600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5169720851455594477085067301876432232187001 : Int) * 1 * (7268740657149628332745906507468801600000000 : Int) = (5169720851455594477085067301876432232187001 : Int) * 113574072767962942699154789179200025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F04LogArgument / pow2z q11EdgeS004G004082F04LogK) = N3.frac (5169720851455594477085067301876432232187001) (7268740657149628332745906507468801600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7268740657149628332745906507468801600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((782001787744 : Int)-1) * 7268740657149628332745906507468801600000000 < (5169720851455594477085067301876432232187001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231391626254523702928149825503861137739775 rfl
  have hInt18 : (5169720851455594477085067301876432232187001 : Int) * 1099511627776 ≤ (782001787744 : Int) * 7268740657149628332745906507468801600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7037349030895104629817756681964940462260224 rfl
  have hBridge19 : (rup (q11EdgeS004G004082F04LogArgument / pow2z q11EdgeS004G004082F04LogK)) = N3.frac (782001787744) 1099511627776 := root129_rup_cert (782001787744 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G004082F04LogUp = N3.frac (24437555867) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (782001787744 : Int) * 34359738368 = (24437555867 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G004082F04LogArgument / pow2z q11EdgeS004G004082F04LogK)) = q11EdgeS004G004082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G004082F04LogY_exact : logCoordinate q11EdgeS004G004082F04LogDown = q11EdgeS004G004082F04LogY := by
  have hBridge1 : q11EdgeS004G004082F04LogDown = N3.frac (782001787743) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((782001787743 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-317509840033 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G004082F04LogDown - (1 : Rat)) = N3.frac (-317509840033) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((782001787743 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1881513415519 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G004082F04LogDown + (1 : Rat)) = N3.frac (1881513415519) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-317509840033 : Int) * 1099511627776 * (1881513415519 : Int) = (-317509840033 : Int) * 1099511627776 * (1881513415519 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G004082F04LogDown - (1 : Rat)) / (q11EdgeS004G004082F04LogDown + (1 : Rat))) = N3.frac (-317509840033) (1881513415519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G004082F04LogDown = ((q11EdgeS004G004082F04LogDown - (1 : Rat)) / (q11EdgeS004G004082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G004082F04LogDown = N3.frac (-317509840033) (1881513415519) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G004082F04LogY = N3.frac (-317509840033) (1881513415519) := rfl
  have hInt23 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-317509840033 : Int) * 1881513415519 = (-317509840033 : Int) * 1881513415519 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G004082F04LogDown = q11EdgeS004G004082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G004082F04LogH0 : Rat := ((1945139399541558388907723544877253308045135533943797988324104824320681809420224190758011972887465632536438577083054510987218028 : Rat) / 1926532906998086255990377901495902472142658672401141192828864891839591100941300878418583340681419753310005671621717760710955465)
def q11EdgeS004G004082F04LogH1 : Rat := ((184565334824930766502582405908863295696760467998692313779032812150017302412496256627195423110798666467 : Rat) / 544204079503392538248021452127107925732657883000270566543466975316710951193091404155894496777951677065)
def q11EdgeS004G004082F04LogH2 : Rat := ((31384749281940741017811675449380297835421880566438772743526865099337616928608 : Rat) / 153725939002831151045460872391931031681194637785630464406791566512082043982665)
def q11EdgeS004G004082F04LogH3 : Rat := ((1268813868871041479516461107803502063997395868634735 : Rat) / 8684853793770520682937078382545854380904883556806453)
def q11EdgeS004G004082F04LogH4 : Rat := ((39848332547217735895402772 : Rat) / 350469180545019341853896739)
def q11EdgeS004G004082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082F04LogP1 : Rat := ((100812498517781249441089 : Rat) / 3540092732777973150039361)
def q11EdgeS004G004082F04LogP2 : Rat := ((10163159857397646615531994133419227874881505921 : Rat) / 12532256556667418012896217002230670102315849288321)
def q11EdgeS004G004082F04LogP3 : Rat := ((1024573538059874143865899300101786913158908275885316324879883894187969 : Rat) / 44365350361567431759151766924078219821412593877526829554629600724987602881)
def q11EdgeS004G004082F04LogP4 : Rat := ((103289818287018952689651473782695647337853325654743050534006005281431186569135536596758058241 : Rat) / 157057454402133488671867662951546298912743977777855863360307929384332164846491025730416882186999041)
def q11EdgeS004G004082F04LogP5 : Rat := ((10412904652961992761183300290137609674676629501654792797396364378714974738252814297789822194852717466767138160464449 : Rat) / 555997952957600651079474141845859299319670612525581873832284240069146060877720311231914384035041775847043483873511619252801)
def q11EdgeS004G004082F04LogP6 : Rat := ((1049750934892528370834395800017697562260213023187371803848441400863979029651075967309307611634812871249603485359741027463297027377904344961 : Rat) / 1968284312704631447922775394319177087518687635281512426894088366174751317637509533285371570818988987040942323755899307309557605302779531138559500161)
theorem q11EdgeS004G004082F04LogH6_exact : hsum (q11EdgeS004G004082F04LogY ^ 2) 6 0 = q11EdgeS004G004082F04LogH6 := by
  have hBridge1 : q11EdgeS004G004082F04LogY = N3.frac (-317509840033) (1881513415519) := rfl
  have hInt2 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317509840033 : Int) * (-317509840033 : Int) * (3540092732777973150039361 : Int) = (100812498517781249441089 : Int) * 1881513415519 * 1881513415519 := rfl
  have hBridge6 : (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) = N3.frac (100812498517781249441089) (3540092732777973150039361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F04LogY ^ 2) = (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) := pow_two q11EdgeS004G004082F04LogY
  have hBridge8 : (q11EdgeS004G004082F04LogY ^ 2) = N3.frac (100812498517781249441089) (3540092732777973150039361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G004082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G004082F04LogH5_exact : hsum (q11EdgeS004G004082F04LogY ^ 2) 5 1 = q11EdgeS004G004082F04LogH5 := by
  have hBridge1 : q11EdgeS004G004082F04LogY = N3.frac (-317509840033) (1881513415519) := rfl
  have hInt2 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317509840033 : Int) * (-317509840033 : Int) * (3540092732777973150039361 : Int) = (100812498517781249441089 : Int) * 1881513415519 * 1881513415519 := rfl
  have hBridge6 : (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) = N3.frac (100812498517781249441089) (3540092732777973150039361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F04LogY ^ 2) = (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) := pow_two q11EdgeS004G004082F04LogY
  have hBridge8 : (q11EdgeS004G004082F04LogY ^ 2) = N3.frac (100812498517781249441089) (3540092732777973150039361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100812498517781249441089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3540092732777973150039361 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G004082F04LogY ^ 2) * q11EdgeS004G004082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082F04LogY ^ 2) * q11EdgeS004G004082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G004082F04LogY ^ 2) * q11EdgeS004G004082F04LogH6)) = q11EdgeS004G004082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F04LogY ^ 2) 5 0 q11EdgeS004G004082F04LogH6 q11EdgeS004G004082F04LogH5 q11EdgeS004G004082F04LogH6_exact hBridge32
theorem q11EdgeS004G004082F04LogH4_exact : hsum (q11EdgeS004G004082F04LogY ^ 2) 4 2 = q11EdgeS004G004082F04LogH4 := by
  have hBridge1 : q11EdgeS004G004082F04LogY = N3.frac (-317509840033) (1881513415519) := rfl
  have hInt2 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317509840033 : Int) * (-317509840033 : Int) * (3540092732777973150039361 : Int) = (100812498517781249441089 : Int) * 1881513415519 * 1881513415519 := rfl
  have hBridge6 : (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) = N3.frac (100812498517781249441089) (3540092732777973150039361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F04LogY ^ 2) = (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) := pow_two q11EdgeS004G004082F04LogY
  have hBridge8 : (q11EdgeS004G004082F04LogY ^ 2) = N3.frac (100812498517781249441089) (3540092732777973150039361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F04LogH4 = N3.frac (39848332547217735895402772) (350469180545019341853896739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38941020060557704650432971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100812498517781249441089 : Int) * (1 : Int) * (38941020060557704650432971 : Int) = (100812498517781249441089 : Int) * 3540092732777973150039361 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G004082F04LogY ^ 2) * q11EdgeS004G004082F04LogH5) = N3.frac (100812498517781249441089) (38941020060557704650432971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38941020060557704650432971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (350469180545019341853896739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38941020060557704650432971 + (100812498517781249441089 : Int) * 9) * (350469180545019341853896739 : Int) = (39848332547217735895402772 : Int) * 9 * 38941020060557704650432971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082F04LogY ^ 2) * q11EdgeS004G004082F04LogH5)) = N3.frac (39848332547217735895402772) (350469180545019341853896739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (350469180545019341853896739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (350469180545019341853896739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39848332547217735895402772 : Int) * 350469180545019341853896739 = (39848332547217735895402772 : Int) * 350469180545019341853896739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G004082F04LogY ^ 2) * q11EdgeS004G004082F04LogH5)) = q11EdgeS004G004082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F04LogY ^ 2) 4 1 q11EdgeS004G004082F04LogH5 q11EdgeS004G004082F04LogH4 q11EdgeS004G004082F04LogH5_exact hBridge32
theorem q11EdgeS004G004082F04LogH3_exact : hsum (q11EdgeS004G004082F04LogY ^ 2) 3 3 = q11EdgeS004G004082F04LogH3 := by
  have hBridge1 : q11EdgeS004G004082F04LogY = N3.frac (-317509840033) (1881513415519) := rfl
  have hInt2 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317509840033 : Int) * (-317509840033 : Int) * (3540092732777973150039361 : Int) = (100812498517781249441089 : Int) * 1881513415519 * 1881513415519 := rfl
  have hBridge6 : (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) = N3.frac (100812498517781249441089) (3540092732777973150039361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F04LogY ^ 2) = (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) := pow_two q11EdgeS004G004082F04LogY
  have hBridge8 : (q11EdgeS004G004082F04LogY ^ 2) = N3.frac (100812498517781249441089) (3540092732777973150039361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F04LogH3 = N3.frac (1268813868871041479516461107803502063997395868634735) (8684853793770520682937078382545854380904883556806453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F04LogH4 = N3.frac (39848332547217735895402772) (350469180545019341853896739) := rfl
  have hInt19 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (350469180545019341853896739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1240693399110074383276725483220836340129269079543779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100812498517781249441089 : Int) * (39848332547217735895402772 : Int) * (1240693399110074383276725483220836340129269079543779 : Int) = (4017209965852442319962232083237960552589541298708 : Int) * 3540092732777973150039361 * 350469180545019341853896739 := rfl
  have hBridge23 : ((q11EdgeS004G004082F04LogY ^ 2) * q11EdgeS004G004082F04LogH4) = N3.frac (4017209965852442319962232083237960552589541298708) (1240693399110074383276725483220836340129269079543779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1240693399110074383276725483220836340129269079543779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8684853793770520682937078382545854380904883556806453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1240693399110074383276725483220836340129269079543779 + (4017209965852442319962232083237960552589541298708 : Int) * 7) * (8684853793770520682937078382545854380904883556806453 : Int) = (1268813868871041479516461107803502063997395868634735 : Int) * 7 * 1240693399110074383276725483220836340129269079543779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082F04LogY ^ 2) * q11EdgeS004G004082F04LogH4)) = N3.frac (1268813868871041479516461107803502063997395868634735) (8684853793770520682937078382545854380904883556806453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8684853793770520682937078382545854380904883556806453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8684853793770520682937078382545854380904883556806453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1268813868871041479516461107803502063997395868634735 : Int) * 8684853793770520682937078382545854380904883556806453 = (1268813868871041479516461107803502063997395868634735 : Int) * 8684853793770520682937078382545854380904883556806453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G004082F04LogY ^ 2) * q11EdgeS004G004082F04LogH4)) = q11EdgeS004G004082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F04LogY ^ 2) 3 2 q11EdgeS004G004082F04LogH4 q11EdgeS004G004082F04LogH3 q11EdgeS004G004082F04LogH4_exact hBridge32
theorem q11EdgeS004G004082F04LogH2_exact : hsum (q11EdgeS004G004082F04LogY ^ 2) 2 4 = q11EdgeS004G004082F04LogH2 := by
  have hBridge1 : q11EdgeS004G004082F04LogY = N3.frac (-317509840033) (1881513415519) := rfl
  have hInt2 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317509840033 : Int) * (-317509840033 : Int) * (3540092732777973150039361 : Int) = (100812498517781249441089 : Int) * 1881513415519 * 1881513415519 := rfl
  have hBridge6 : (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) = N3.frac (100812498517781249441089) (3540092732777973150039361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F04LogY ^ 2) = (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) := pow_two q11EdgeS004G004082F04LogY
  have hBridge8 : (q11EdgeS004G004082F04LogY ^ 2) = N3.frac (100812498517781249441089) (3540092732777973150039361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F04LogH2 = N3.frac (31384749281940741017811675449380297835421880566438772743526865099337616928608) (153725939002831151045460872391931031681194637785630464406791566512082043982665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F04LogH3 = N3.frac (1268813868871041479516461107803502063997395868634735) (8684853793770520682937078382545854380904883556806453) := rfl
  have hInt19 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8684853793770520682937078382545854380904883556806453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30745187800566230209092174478386206336238927557126092881358313302416408796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100812498517781249441089 : Int) * (1268813868871041479516461107803502063997395868634735 : Int) * (30745187800566230209092174478386206336238927557126092881358313302416408796533 : Int) = (127912296274902161743900194198818299836590601862535972433710359384241626415 : Int) * 3540092732777973150039361 * 8684853793770520682937078382545854380904883556806453 := rfl
  have hBridge23 : ((q11EdgeS004G004082F04LogY ^ 2) * q11EdgeS004G004082F04LogH3) = N3.frac (127912296274902161743900194198818299836590601862535972433710359384241626415) (30745187800566230209092174478386206336238927557126092881358313302416408796533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30745187800566230209092174478386206336238927557126092881358313302416408796533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (153725939002831151045460872391931031681194637785630464406791566512082043982665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30745187800566230209092174478386206336238927557126092881358313302416408796533 + (127912296274902161743900194198818299836590601862535972433710359384241626415 : Int) * 5) * (153725939002831151045460872391931031681194637785630464406791566512082043982665 : Int) = (31384749281940741017811675449380297835421880566438772743526865099337616928608 : Int) * 5 * 30745187800566230209092174478386206336238927557126092881358313302416408796533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082F04LogY ^ 2) * q11EdgeS004G004082F04LogH3)) = N3.frac (31384749281940741017811675449380297835421880566438772743526865099337616928608) (153725939002831151045460872391931031681194637785630464406791566512082043982665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153725939002831151045460872391931031681194637785630464406791566512082043982665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153725939002831151045460872391931031681194637785630464406791566512082043982665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31384749281940741017811675449380297835421880566438772743526865099337616928608 : Int) * 153725939002831151045460872391931031681194637785630464406791566512082043982665 = (31384749281940741017811675449380297835421880566438772743526865099337616928608 : Int) * 153725939002831151045460872391931031681194637785630464406791566512082043982665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G004082F04LogY ^ 2) * q11EdgeS004G004082F04LogH3)) = q11EdgeS004G004082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F04LogY ^ 2) 2 3 q11EdgeS004G004082F04LogH3 q11EdgeS004G004082F04LogH2 q11EdgeS004G004082F04LogH3_exact hBridge32
theorem q11EdgeS004G004082F04LogH1_exact : hsum (q11EdgeS004G004082F04LogY ^ 2) 1 5 = q11EdgeS004G004082F04LogH1 := by
  have hBridge1 : q11EdgeS004G004082F04LogY = N3.frac (-317509840033) (1881513415519) := rfl
  have hInt2 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317509840033 : Int) * (-317509840033 : Int) * (3540092732777973150039361 : Int) = (100812498517781249441089 : Int) * 1881513415519 * 1881513415519 := rfl
  have hBridge6 : (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) = N3.frac (100812498517781249441089) (3540092732777973150039361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F04LogY ^ 2) = (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) := pow_two q11EdgeS004G004082F04LogY
  have hBridge8 : (q11EdgeS004G004082F04LogY ^ 2) = N3.frac (100812498517781249441089) (3540092732777973150039361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F04LogH1 = N3.frac (184565334824930766502582405908863295696760467998692313779032812150017302412496256627195423110798666467) (544204079503392538248021452127107925732657883000270566543466975316710951193091404155894496777951677065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F04LogH2 = N3.frac (31384749281940741017811675449380297835421880566438772743526865099337616928608) (153725939002831151045460872391931031681194637785630464406791566512082043982665) := rfl
  have hInt19 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153725939002831151045460872391931031681194637785630464406791566512082043982665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (544204079503392538248021452127107925732657883000270566543466975316710951193091404155894496777951677065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100812498517781249441089 : Int) * (31384749281940741017811675449380297835421880566438772743526865099337616928608 : Int) * (544204079503392538248021452127107925732657883000270566543466975316710951193091404155894496777951677065 : Int) = (3163974990466587086575255199827320452541173665268791597877153711113652014799121908563924184814774112 : Int) * 3540092732777973150039361 * 153725939002831151045460872391931031681194637785630464406791566512082043982665 := rfl
  have hBridge23 : ((q11EdgeS004G004082F04LogY ^ 2) * q11EdgeS004G004082F04LogH2) = N3.frac (3163974990466587086575255199827320452541173665268791597877153711113652014799121908563924184814774112) (544204079503392538248021452127107925732657883000270566543466975316710951193091404155894496777951677065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (544204079503392538248021452127107925732657883000270566543466975316710951193091404155894496777951677065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (544204079503392538248021452127107925732657883000270566543466975316710951193091404155894496777951677065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 544204079503392538248021452127107925732657883000270566543466975316710951193091404155894496777951677065 + (3163974990466587086575255199827320452541173665268791597877153711113652014799121908563924184814774112 : Int) * 3) * (544204079503392538248021452127107925732657883000270566543466975316710951193091404155894496777951677065 : Int) = (184565334824930766502582405908863295696760467998692313779032812150017302412496256627195423110798666467 : Int) * 3 * 544204079503392538248021452127107925732657883000270566543466975316710951193091404155894496777951677065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082F04LogY ^ 2) * q11EdgeS004G004082F04LogH2)) = N3.frac (184565334824930766502582405908863295696760467998692313779032812150017302412496256627195423110798666467) (544204079503392538248021452127107925732657883000270566543466975316710951193091404155894496777951677065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (544204079503392538248021452127107925732657883000270566543466975316710951193091404155894496777951677065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (544204079503392538248021452127107925732657883000270566543466975316710951193091404155894496777951677065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (184565334824930766502582405908863295696760467998692313779032812150017302412496256627195423110798666467 : Int) * 544204079503392538248021452127107925732657883000270566543466975316710951193091404155894496777951677065 = (184565334824930766502582405908863295696760467998692313779032812150017302412496256627195423110798666467 : Int) * 544204079503392538248021452127107925732657883000270566543466975316710951193091404155894496777951677065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G004082F04LogY ^ 2) * q11EdgeS004G004082F04LogH2)) = q11EdgeS004G004082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F04LogY ^ 2) 1 4 q11EdgeS004G004082F04LogH2 q11EdgeS004G004082F04LogH1 q11EdgeS004G004082F04LogH2_exact hBridge32
theorem q11EdgeS004G004082F04LogH0_exact : hsum (q11EdgeS004G004082F04LogY ^ 2) 0 6 = q11EdgeS004G004082F04LogH0 := by
  have hBridge1 : q11EdgeS004G004082F04LogY = N3.frac (-317509840033) (1881513415519) := rfl
  have hInt2 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-317509840033 : Int) * (-317509840033 : Int) * (3540092732777973150039361 : Int) = (100812498517781249441089 : Int) * 1881513415519 * 1881513415519 := rfl
  have hBridge6 : (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) = N3.frac (100812498517781249441089) (3540092732777973150039361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F04LogY ^ 2) = (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) := pow_two q11EdgeS004G004082F04LogY
  have hBridge8 : (q11EdgeS004G004082F04LogY ^ 2) = N3.frac (100812498517781249441089) (3540092732777973150039361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G004082F04LogH0 = N3.frac (1945139399541558388907723544877253308045135533943797988324104824320681809420224190758011972887465632536438577083054510987218028) (1926532906998086255990377901495902472142658672401141192828864891839591100941300878418583340681419753310005671621717760710955465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G004082F04LogH1 = N3.frac (184565334824930766502582405908863295696760467998692313779032812150017302412496256627195423110798666467) (544204079503392538248021452127107925732657883000270566543466975316710951193091404155894496777951677065) := rfl
  have hInt19 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (544204079503392538248021452127107925732657883000270566543466975316710951193091404155894496777951677065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1926532906998086255990377901495902472142658672401141192828864891839591100941300878418583340681419753310005671621717760710955465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (100812498517781249441089 : Int) * (184565334824930766502582405908863295696760467998692313779032812150017302412496256627195423110798666467 : Int) * (1926532906998086255990377901495902472142658672401141192828864891839591100941300878418583340681419753310005671621717760710955465 : Int) = (18606492543472132917345643381350835902476861542656795495239932481090708478923312339428632206045879226432905461336750276262563 : Int) * 3540092732777973150039361 * 544204079503392538248021452127107925732657883000270566543466975316710951193091404155894496777951677065 := rfl
  have hBridge23 : ((q11EdgeS004G004082F04LogY ^ 2) * q11EdgeS004G004082F04LogH1) = N3.frac (18606492543472132917345643381350835902476861542656795495239932481090708478923312339428632206045879226432905461336750276262563) (1926532906998086255990377901495902472142658672401141192828864891839591100941300878418583340681419753310005671621717760710955465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1926532906998086255990377901495902472142658672401141192828864891839591100941300878418583340681419753310005671621717760710955465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1926532906998086255990377901495902472142658672401141192828864891839591100941300878418583340681419753310005671621717760710955465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1926532906998086255990377901495902472142658672401141192828864891839591100941300878418583340681419753310005671621717760710955465 + (18606492543472132917345643381350835902476861542656795495239932481090708478923312339428632206045879226432905461336750276262563 : Int) * 1) * (1926532906998086255990377901495902472142658672401141192828864891839591100941300878418583340681419753310005671621717760710955465 : Int) = (1945139399541558388907723544877253308045135533943797988324104824320681809420224190758011972887465632536438577083054510987218028 : Int) * 1 * 1926532906998086255990377901495902472142658672401141192828864891839591100941300878418583340681419753310005671621717760710955465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082F04LogY ^ 2) * q11EdgeS004G004082F04LogH1)) = N3.frac (1945139399541558388907723544877253308045135533943797988324104824320681809420224190758011972887465632536438577083054510987218028) (1926532906998086255990377901495902472142658672401141192828864891839591100941300878418583340681419753310005671621717760710955465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1926532906998086255990377901495902472142658672401141192828864891839591100941300878418583340681419753310005671621717760710955465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1926532906998086255990377901495902472142658672401141192828864891839591100941300878418583340681419753310005671621717760710955465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1945139399541558388907723544877253308045135533943797988324104824320681809420224190758011972887465632536438577083054510987218028 : Int) * 1926532906998086255990377901495902472142658672401141192828864891839591100941300878418583340681419753310005671621717760710955465 = (1945139399541558388907723544877253308045135533943797988324104824320681809420224190758011972887465632536438577083054510987218028 : Int) * 1926532906998086255990377901495902472142658672401141192828864891839591100941300878418583340681419753310005671621717760710955465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G004082F04LogY ^ 2) * q11EdgeS004G004082F04LogH1)) = q11EdgeS004G004082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G004082F04LogY ^ 2) 0 5 q11EdgeS004G004082F04LogH1 q11EdgeS004G004082F04LogH0 q11EdgeS004G004082F04LogH1_exact hBridge32
theorem q11EdgeS004G004082F04LogP0_exact : (q11EdgeS004G004082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G004082F04LogP0 := by
  have hBridge1 : q11EdgeS004G004082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G004082F04LogP1_exact : (q11EdgeS004G004082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G004082F04LogP1 := by
  have hBridge1 : q11EdgeS004G004082F04LogP1 = N3.frac (100812498517781249441089) (3540092732777973150039361) := rfl
  have hBridge2 : q11EdgeS004G004082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082F04LogY = N3.frac (-317509840033) (1881513415519) := rfl
  have hInt4 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317509840033 : Int) * (-317509840033 : Int) * (3540092732777973150039361 : Int) = (100812498517781249441089 : Int) * 1881513415519 * 1881513415519 := rfl
  have hBridge8 : (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) = N3.frac (100812498517781249441089) (3540092732777973150039361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F04LogY ^ 2) = (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) := pow_two q11EdgeS004G004082F04LogY
  have hBridge10 : (q11EdgeS004G004082F04LogY ^ 2) = N3.frac (100812498517781249441089) (3540092732777973150039361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (100812498517781249441089 : Int) * (3540092732777973150039361 : Int) = (100812498517781249441089 : Int) * 1 * 3540092732777973150039361 := rfl
  have hBridge15 : (q11EdgeS004G004082F04LogP0 * (q11EdgeS004G004082F04LogY ^ 2)) = N3.frac (100812498517781249441089) (3540092732777973150039361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100812498517781249441089 : Int) * 3540092732777973150039361 = (100812498517781249441089 : Int) * 3540092732777973150039361 := rfl
  have hBridge19 : (q11EdgeS004G004082F04LogP0 * (q11EdgeS004G004082F04LogY ^ 2)) = q11EdgeS004G004082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F04LogY ^ 2) 0 q11EdgeS004G004082F04LogP0 q11EdgeS004G004082F04LogP1 q11EdgeS004G004082F04LogP0_exact hBridge19
theorem q11EdgeS004G004082F04LogP2_exact : (q11EdgeS004G004082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G004082F04LogP2 := by
  have hBridge1 : q11EdgeS004G004082F04LogP2 = N3.frac (10163159857397646615531994133419227874881505921) (12532256556667418012896217002230670102315849288321) := rfl
  have hBridge2 : q11EdgeS004G004082F04LogP1 = N3.frac (100812498517781249441089) (3540092732777973150039361) := rfl
  have hBridge3 : q11EdgeS004G004082F04LogY = N3.frac (-317509840033) (1881513415519) := rfl
  have hInt4 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317509840033 : Int) * (-317509840033 : Int) * (3540092732777973150039361 : Int) = (100812498517781249441089 : Int) * 1881513415519 * 1881513415519 := rfl
  have hBridge8 : (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) = N3.frac (100812498517781249441089) (3540092732777973150039361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F04LogY ^ 2) = (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) := pow_two q11EdgeS004G004082F04LogY
  have hBridge10 : (q11EdgeS004G004082F04LogY ^ 2) = N3.frac (100812498517781249441089) (3540092732777973150039361) := hBridge9.trans hBridge8
  have hInt11 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12532256556667418012896217002230670102315849288321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100812498517781249441089 : Int) * (100812498517781249441089 : Int) * (12532256556667418012896217002230670102315849288321 : Int) = (10163159857397646615531994133419227874881505921 : Int) * 3540092732777973150039361 * 3540092732777973150039361 := rfl
  have hBridge15 : (q11EdgeS004G004082F04LogP1 * (q11EdgeS004G004082F04LogY ^ 2)) = N3.frac (10163159857397646615531994133419227874881505921) (12532256556667418012896217002230670102315849288321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12532256556667418012896217002230670102315849288321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12532256556667418012896217002230670102315849288321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10163159857397646615531994133419227874881505921 : Int) * 12532256556667418012896217002230670102315849288321 = (10163159857397646615531994133419227874881505921 : Int) * 12532256556667418012896217002230670102315849288321 := rfl
  have hBridge19 : (q11EdgeS004G004082F04LogP1 * (q11EdgeS004G004082F04LogY ^ 2)) = q11EdgeS004G004082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F04LogY ^ 2) 1 q11EdgeS004G004082F04LogP1 q11EdgeS004G004082F04LogP2 q11EdgeS004G004082F04LogP1_exact hBridge19
theorem q11EdgeS004G004082F04LogP3_exact : (q11EdgeS004G004082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G004082F04LogP3 := by
  have hBridge1 : q11EdgeS004G004082F04LogP3 = N3.frac (1024573538059874143865899300101786913158908275885316324879883894187969) (44365350361567431759151766924078219821412593877526829554629600724987602881) := rfl
  have hBridge2 : q11EdgeS004G004082F04LogP2 = N3.frac (10163159857397646615531994133419227874881505921) (12532256556667418012896217002230670102315849288321) := rfl
  have hBridge3 : q11EdgeS004G004082F04LogY = N3.frac (-317509840033) (1881513415519) := rfl
  have hInt4 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317509840033 : Int) * (-317509840033 : Int) * (3540092732777973150039361 : Int) = (100812498517781249441089 : Int) * 1881513415519 * 1881513415519 := rfl
  have hBridge8 : (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) = N3.frac (100812498517781249441089) (3540092732777973150039361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F04LogY ^ 2) = (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) := pow_two q11EdgeS004G004082F04LogY
  have hBridge10 : (q11EdgeS004G004082F04LogY ^ 2) = N3.frac (100812498517781249441089) (3540092732777973150039361) := hBridge9.trans hBridge8
  have hInt11 : (12532256556667418012896217002230670102315849288321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44365350361567431759151766924078219821412593877526829554629600724987602881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10163159857397646615531994133419227874881505921 : Int) * (100812498517781249441089 : Int) * (44365350361567431759151766924078219821412593877526829554629600724987602881 : Int) = (1024573538059874143865899300101786913158908275885316324879883894187969 : Int) * 12532256556667418012896217002230670102315849288321 * 3540092732777973150039361 := rfl
  have hBridge15 : (q11EdgeS004G004082F04LogP2 * (q11EdgeS004G004082F04LogY ^ 2)) = N3.frac (1024573538059874143865899300101786913158908275885316324879883894187969) (44365350361567431759151766924078219821412593877526829554629600724987602881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44365350361567431759151766924078219821412593877526829554629600724987602881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44365350361567431759151766924078219821412593877526829554629600724987602881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1024573538059874143865899300101786913158908275885316324879883894187969 : Int) * 44365350361567431759151766924078219821412593877526829554629600724987602881 = (1024573538059874143865899300101786913158908275885316324879883894187969 : Int) * 44365350361567431759151766924078219821412593877526829554629600724987602881 := rfl
  have hBridge19 : (q11EdgeS004G004082F04LogP2 * (q11EdgeS004G004082F04LogY ^ 2)) = q11EdgeS004G004082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F04LogY ^ 2) 2 q11EdgeS004G004082F04LogP2 q11EdgeS004G004082F04LogP3 q11EdgeS004G004082F04LogP2_exact hBridge19
theorem q11EdgeS004G004082F04LogP4_exact : (q11EdgeS004G004082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G004082F04LogP4 := by
  have hBridge1 : q11EdgeS004G004082F04LogP4 = N3.frac (103289818287018952689651473782695647337853325654743050534006005281431186569135536596758058241) (157057454402133488671867662951546298912743977777855863360307929384332164846491025730416882186999041) := rfl
  have hBridge2 : q11EdgeS004G004082F04LogP3 = N3.frac (1024573538059874143865899300101786913158908275885316324879883894187969) (44365350361567431759151766924078219821412593877526829554629600724987602881) := rfl
  have hBridge3 : q11EdgeS004G004082F04LogY = N3.frac (-317509840033) (1881513415519) := rfl
  have hInt4 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317509840033 : Int) * (-317509840033 : Int) * (3540092732777973150039361 : Int) = (100812498517781249441089 : Int) * 1881513415519 * 1881513415519 := rfl
  have hBridge8 : (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) = N3.frac (100812498517781249441089) (3540092732777973150039361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F04LogY ^ 2) = (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) := pow_two q11EdgeS004G004082F04LogY
  have hBridge10 : (q11EdgeS004G004082F04LogY ^ 2) = N3.frac (100812498517781249441089) (3540092732777973150039361) := hBridge9.trans hBridge8
  have hInt11 : (44365350361567431759151766924078219821412593877526829554629600724987602881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (157057454402133488671867662951546298912743977777855863360307929384332164846491025730416882186999041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1024573538059874143865899300101786913158908275885316324879883894187969 : Int) * (100812498517781249441089 : Int) * (157057454402133488671867662951546298912743977777855863360307929384332164846491025730416882186999041 : Int) = (103289818287018952689651473782695647337853325654743050534006005281431186569135536596758058241 : Int) * 44365350361567431759151766924078219821412593877526829554629600724987602881 * 3540092732777973150039361 := rfl
  have hBridge15 : (q11EdgeS004G004082F04LogP3 * (q11EdgeS004G004082F04LogY ^ 2)) = N3.frac (103289818287018952689651473782695647337853325654743050534006005281431186569135536596758058241) (157057454402133488671867662951546298912743977777855863360307929384332164846491025730416882186999041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (157057454402133488671867662951546298912743977777855863360307929384332164846491025730416882186999041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (157057454402133488671867662951546298912743977777855863360307929384332164846491025730416882186999041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103289818287018952689651473782695647337853325654743050534006005281431186569135536596758058241 : Int) * 157057454402133488671867662951546298912743977777855863360307929384332164846491025730416882186999041 = (103289818287018952689651473782695647337853325654743050534006005281431186569135536596758058241 : Int) * 157057454402133488671867662951546298912743977777855863360307929384332164846491025730416882186999041 := rfl
  have hBridge19 : (q11EdgeS004G004082F04LogP3 * (q11EdgeS004G004082F04LogY ^ 2)) = q11EdgeS004G004082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F04LogY ^ 2) 3 q11EdgeS004G004082F04LogP3 q11EdgeS004G004082F04LogP4 q11EdgeS004G004082F04LogP3_exact hBridge19
theorem q11EdgeS004G004082F04LogP5_exact : (q11EdgeS004G004082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G004082F04LogP5 := by
  have hBridge1 : q11EdgeS004G004082F04LogP5 = N3.frac (10412904652961992761183300290137609674676629501654792797396364378714974738252814297789822194852717466767138160464449) (555997952957600651079474141845859299319670612525581873832284240069146060877720311231914384035041775847043483873511619252801) := rfl
  have hBridge2 : q11EdgeS004G004082F04LogP4 = N3.frac (103289818287018952689651473782695647337853325654743050534006005281431186569135536596758058241) (157057454402133488671867662951546298912743977777855863360307929384332164846491025730416882186999041) := rfl
  have hBridge3 : q11EdgeS004G004082F04LogY = N3.frac (-317509840033) (1881513415519) := rfl
  have hInt4 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317509840033 : Int) * (-317509840033 : Int) * (3540092732777973150039361 : Int) = (100812498517781249441089 : Int) * 1881513415519 * 1881513415519 := rfl
  have hBridge8 : (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) = N3.frac (100812498517781249441089) (3540092732777973150039361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F04LogY ^ 2) = (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) := pow_two q11EdgeS004G004082F04LogY
  have hBridge10 : (q11EdgeS004G004082F04LogY ^ 2) = N3.frac (100812498517781249441089) (3540092732777973150039361) := hBridge9.trans hBridge8
  have hInt11 : (157057454402133488671867662951546298912743977777855863360307929384332164846491025730416882186999041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (555997952957600651079474141845859299319670612525581873832284240069146060877720311231914384035041775847043483873511619252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103289818287018952689651473782695647337853325654743050534006005281431186569135536596758058241 : Int) * (100812498517781249441089 : Int) * (555997952957600651079474141845859299319670612525581873832284240069146060877720311231914384035041775847043483873511619252801 : Int) = (10412904652961992761183300290137609674676629501654792797396364378714974738252814297789822194852717466767138160464449 : Int) * 157057454402133488671867662951546298912743977777855863360307929384332164846491025730416882186999041 * 3540092732777973150039361 := rfl
  have hBridge15 : (q11EdgeS004G004082F04LogP4 * (q11EdgeS004G004082F04LogY ^ 2)) = N3.frac (10412904652961992761183300290137609674676629501654792797396364378714974738252814297789822194852717466767138160464449) (555997952957600651079474141845859299319670612525581873832284240069146060877720311231914384035041775847043483873511619252801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (555997952957600651079474141845859299319670612525581873832284240069146060877720311231914384035041775847043483873511619252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (555997952957600651079474141845859299319670612525581873832284240069146060877720311231914384035041775847043483873511619252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10412904652961992761183300290137609674676629501654792797396364378714974738252814297789822194852717466767138160464449 : Int) * 555997952957600651079474141845859299319670612525581873832284240069146060877720311231914384035041775847043483873511619252801 = (10412904652961992761183300290137609674676629501654792797396364378714974738252814297789822194852717466767138160464449 : Int) * 555997952957600651079474141845859299319670612525581873832284240069146060877720311231914384035041775847043483873511619252801 := rfl
  have hBridge19 : (q11EdgeS004G004082F04LogP4 * (q11EdgeS004G004082F04LogY ^ 2)) = q11EdgeS004G004082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F04LogY ^ 2) 4 q11EdgeS004G004082F04LogP4 q11EdgeS004G004082F04LogP5 q11EdgeS004G004082F04LogP4_exact hBridge19
theorem q11EdgeS004G004082F04LogP6_exact : (q11EdgeS004G004082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G004082F04LogP6 := by
  have hBridge1 : q11EdgeS004G004082F04LogP6 = N3.frac (1049750934892528370834395800017697562260213023187371803848441400863979029651075967309307611634812871249603485359741027463297027377904344961) (1968284312704631447922775394319177087518687635281512426894088366174751317637509533285371570818988987040942323755899307309557605302779531138559500161) := rfl
  have hBridge2 : q11EdgeS004G004082F04LogP5 = N3.frac (10412904652961992761183300290137609674676629501654792797396364378714974738252814297789822194852717466767138160464449) (555997952957600651079474141845859299319670612525581873832284240069146060877720311231914384035041775847043483873511619252801) := rfl
  have hBridge3 : q11EdgeS004G004082F04LogY = N3.frac (-317509840033) (1881513415519) := rfl
  have hInt4 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-317509840033 : Int) * (-317509840033 : Int) * (3540092732777973150039361 : Int) = (100812498517781249441089 : Int) * 1881513415519 * 1881513415519 := rfl
  have hBridge8 : (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) = N3.frac (100812498517781249441089) (3540092732777973150039361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F04LogY ^ 2) = (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) := pow_two q11EdgeS004G004082F04LogY
  have hBridge10 : (q11EdgeS004G004082F04LogY ^ 2) = N3.frac (100812498517781249441089) (3540092732777973150039361) := hBridge9.trans hBridge8
  have hInt11 : (555997952957600651079474141845859299319670612525581873832284240069146060877720311231914384035041775847043483873511619252801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1968284312704631447922775394319177087518687635281512426894088366174751317637509533285371570818988987040942323755899307309557605302779531138559500161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10412904652961992761183300290137609674676629501654792797396364378714974738252814297789822194852717466767138160464449 : Int) * (100812498517781249441089 : Int) * (1968284312704631447922775394319177087518687635281512426894088366174751317637509533285371570818988987040942323755899307309557605302779531138559500161 : Int) = (1049750934892528370834395800017697562260213023187371803848441400863979029651075967309307611634812871249603485359741027463297027377904344961 : Int) * 555997952957600651079474141845859299319670612525581873832284240069146060877720311231914384035041775847043483873511619252801 * 3540092732777973150039361 := rfl
  have hBridge15 : (q11EdgeS004G004082F04LogP5 * (q11EdgeS004G004082F04LogY ^ 2)) = N3.frac (1049750934892528370834395800017697562260213023187371803848441400863979029651075967309307611634812871249603485359741027463297027377904344961) (1968284312704631447922775394319177087518687635281512426894088366174751317637509533285371570818988987040942323755899307309557605302779531138559500161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1968284312704631447922775394319177087518687635281512426894088366174751317637509533285371570818988987040942323755899307309557605302779531138559500161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1968284312704631447922775394319177087518687635281512426894088366174751317637509533285371570818988987040942323755899307309557605302779531138559500161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1049750934892528370834395800017697562260213023187371803848441400863979029651075967309307611634812871249603485359741027463297027377904344961 : Int) * 1968284312704631447922775394319177087518687635281512426894088366174751317637509533285371570818988987040942323755899307309557605302779531138559500161 = (1049750934892528370834395800017697562260213023187371803848441400863979029651075967309307611634812871249603485359741027463297027377904344961 : Int) * 1968284312704631447922775394319177087518687635281512426894088366174751317637509533285371570818988987040942323755899307309557605302779531138559500161 := rfl
  have hBridge19 : (q11EdgeS004G004082F04LogP5 * (q11EdgeS004G004082F04LogY ^ 2)) = q11EdgeS004G004082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F04LogY ^ 2) 5 q11EdgeS004G004082F04LogP5 q11EdgeS004G004082F04LogP6 q11EdgeS004G004082F04LogP5_exact hBridge19
def q11EdgeS004G004082F04LogPositive : QI := ⟨((2099032966851 : Rat) / 549755813888), ((131189560441 : Rat) / 34359738368)⟩
theorem q11EdgeS004G004082F04LogPositive_exact : logPos q11EdgeS004G004082F04LogArgument q11EdgeS004G004082F04LogK = q11EdgeS004G004082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G004082F04LogArgument q11EdgeS004G004082F04LogK q11EdgeS004G004082F04LogDown q11EdgeS004G004082F04LogUp q11EdgeS004G004082F04LogY q11EdgeS004G004082F04LogH0 q11EdgeS004G004082F04LogP6 q11EdgeS004G004082F04LogPositive
    q11EdgeS004G004082F04LogDown_exact q11EdgeS004G004082F04LogUp_exact q11EdgeS004G004082F04LogY_exact q11EdgeS004G004082F04LogH0_exact q11EdgeS004G004082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F04LogDown = N3.frac (782001787743) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082F04LogUp = N3.frac (24437555867) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G004082F04LogY = N3.frac (-317509840033) (1881513415519) := rfl
  have hBridge7 : q11EdgeS004G004082F04LogH0 = N3.frac (1945139399541558388907723544877253308045135533943797988324104824320681809420224190758011972887465632536438577083054510987218028) (1926532906998086255990377901495902472142658672401141192828864891839591100941300878418583340681419753310005671621717760710955465) := rfl
  have hBridge8 : q11EdgeS004G004082F04LogP6 = N3.frac (1049750934892528370834395800017697562260213023187371803848441400863979029651075967309307611634812871249603485359741027463297027377904344961) (1968284312704631447922775394319177087518687635281512426894088366174751317637509533285371570818988987040942323755899307309557605302779531138559500161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (782001787743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782001787742 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G004082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1881513415519 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1881513415518 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-317509840033 : Int) * 1 < (0 : Int) * 1881513415519 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317509840032 rfl
  have hBridge16 : q11EdgeS004G004082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G004082F04LogY) = N3.frac (317509840033) (1881513415519) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-317509840033) (1881513415519))
  have hInt18 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1926532906998086255990377901495902472142658672401141192828864891839591100941300878418583340681419753310005671621717760710955465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3624797509955717248705026899443095199744449468930877266592803372296895563400424511684383696686851260912423176850239715693094162674048861335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-317509840033 : Int) * (1945139399541558388907723544877253308045135533943797988324104824320681809420224190758011972887465632536438577083054510987218028 : Int) * (3624797509955717248705026899443095199744449468930877266592803372296895563400424511684383696686851260912423176850239715693094162674048861335 : Int) = (-617600899590325877597620504332164394457831055326299340885253724527983249202508375282573258524597946097429772653170777538570636977973714924 : Int) * 1881513415519 * 1926532906998086255990377901495902472142658672401141192828864891839591100941300878418583340681419753310005671621717760710955465 := rfl
  have hBridge22 : (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogH0) = N3.frac (-617600899590325877597620504332164394457831055326299340885253724527983249202508375282573258524597946097429772653170777538570636977973714924) (3624797509955717248705026899443095199744449468930877266592803372296895563400424511684383696686851260912423176850239715693094162674048861335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3624797509955717248705026899443095199744449468930877266592803372296895563400424511684383696686851260912423176850239715693094162674048861335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3624797509955717248705026899443095199744449468930877266592803372296895563400424511684383696686851260912423176850239715693094162674048861335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-617600899590325877597620504332164394457831055326299340885253724527983249202508375282573258524597946097429772653170777538570636977973714924 : Int) * (3624797509955717248705026899443095199744449468930877266592803372296895563400424511684383696686851260912423176850239715693094162674048861335 : Int) = (-1235201799180651755195241008664328788915662110652598681770507449055966498405016750565146517049195892194859545306341555077141273955947429848 : Int) * 1 * 3624797509955717248705026899443095199744449468930877266592803372296895563400424511684383696686851260912423176850239715693094162674048861335 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogH0)) = N3.frac (-1235201799180651755195241008664328788915662110652598681770507449055966498405016750565146517049195892194859545306341555077141273955947429848) (3624797509955717248705026899443095199744449468930877266592803372296895563400424511684383696686851260912423176850239715693094162674048861335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1968284312704631447922775394319177087518687635281512426894088366174751317637509533285371570818988987040942323755899307309557605302779531138559500161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3703353339909358560191279509915366911578692757398991815401538994711258700468596227920683081530658161109849420662246798121451932586115221776752499989528540398559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (317509840033 : Int) * (1049750934892528370834395800017697562260213023187371803848441400863979029651075967309307611634812871249603485359741027463297027377904344961 : Int) * (3703353339909358560191279509915366911578692757398991815401538994711258700468596227920683081530658161109849420662246798121451932586115221776752499989528540398559 : Int) = (333306251412218881070543113197826211562214294912725741225613282964696409696379694186708997202158724364351027451250631088178498941522830007342759623713 : Int) * 1881513415519 * 1968284312704631447922775394319177087518687635281512426894088366174751317637509533285371570818988987040942323755899307309557605302779531138559500161 := rfl
  have hBridge32 : ((-q11EdgeS004G004082F04LogY) * q11EdgeS004G004082F04LogP6) = N3.frac (333306251412218881070543113197826211562214294912725741225613282964696409696379694186708997202158724364351027451250631088178498941522830007342759623713) (3703353339909358560191279509915366911578692757398991815401538994711258700468596227920683081530658161109849420662246798121451932586115221776752499989528540398559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1881513415519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-317509840033 : Int) * (-317509840033 : Int) * (3540092732777973150039361 : Int) = (100812498517781249441089 : Int) * 1881513415519 * 1881513415519 := rfl
  have hBridge37 : (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) = N3.frac (100812498517781249441089) (3540092732777973150039361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G004082F04LogY ^ 2) = (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogY) := pow_two q11EdgeS004G004082F04LogY
  have hBridge39 : (q11EdgeS004G004082F04LogY ^ 2) = N3.frac (100812498517781249441089) (3540092732777973150039361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3540092732777973150039361 - (100812498517781249441089 : Int) * 1) * (3540092732777973150039361 : Int) = (3439280234260191900598272 : Int) * 1 * 3540092732777973150039361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G004082F04LogY ^ 2)) = N3.frac (3439280234260191900598272) (3540092732777973150039361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3703353339909358560191279509915366911578692757398991815401538994711258700468596227920683081530658161109849420662246798121451932586115221776752499989528540398559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3540092732777973150039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3597891610154764647088982093613998062509618656505561491598615977583566502328634958192998011975575641321353239469827079336893359286530861700398567735907286253568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3439280234260191900598272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (333306251412218881070543113197826211562214294912725741225613282964696409696379694186708997202158724364351027451250631088178498941522830007342759623713 : Int) * 3540092732777973150039361 * (3597891610154764647088982093613998062509618656505561491598615977583566502328634958192998011975575641321353239469827079336893359286530861700398567735907286253568 : Int) = (333306251412218881070543113197826211562214294912725741225613282964696409696379694186708997202158724364351027451250631088178498941522830007342759623713 : Int) * 3703353339909358560191279509915366911578692757398991815401538994711258700468596227920683081530658161109849420662246798121451932586115221776752499989528540398559 * (3439280234260191900598272 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G004082F04LogY) * q11EdgeS004G004082F04LogP6) / ((1 : Rat) - (q11EdgeS004G004082F04LogY ^ 2))) = N3.frac (333306251412218881070543113197826211562214294912725741225613282964696409696379694186708997202158724364351027451250631088178498941522830007342759623713) (3597891610154764647088982093613998062509618656505561491598615977583566502328634958192998011975575641321353239469827079336893359286530861700398567735907286253568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3597891610154764647088982093613998062509618656505561491598615977583566502328634958192998011975575641321353239469827079336893359286530861700398567735907286253568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1798945805077382323544491046806999031254809328252780745799307988791783251164317479096499005987787820660676619734913539668446679643265430850199283867953643126784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (333306251412218881070543113197826211562214294912725741225613282964696409696379694186708997202158724364351027451250631088178498941522830007342759623713 : Int) * (1798945805077382323544491046806999031254809328252780745799307988791783251164317479096499005987787820660676619734913539668446679643265430850199283867953643126784 : Int) = (333306251412218881070543113197826211562214294912725741225613282964696409696379694186708997202158724364351027451250631088178498941522830007342759623713 : Int) * 1 * 3597891610154764647088982093613998062509618656505561491598615977583566502328634958192998011975575641321353239469827079336893359286530861700398567735907286253568 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G004082F04LogY) * q11EdgeS004G004082F04LogP6) / ((1 : Rat) - (q11EdgeS004G004082F04LogY ^ 2)))) = N3.frac (333306251412218881070543113197826211562214294912725741225613282964696409696379694186708997202158724364351027451250631088178498941522830007342759623713) (1798945805077382323544491046806999031254809328252780745799307988791783251164317479096499005987787820660676619734913539668446679643265430850199283867953643126784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G004082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G004082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G004082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G004082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((24437555867 : Int) * 1099511627776 - (782001787743 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G004082F04LogUp - q11EdgeS004G004082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (782001787743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (782001787743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (782001787743 : Int) = (1 : Int) * 1099511627776 * (782001787743 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G004082F04LogUp - q11EdgeS004G004082F04LogDown) / q11EdgeS004G004082F04LogDown) = N3.frac (1) (782001787743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3624797509955717248705026899443095199744449468930877266592803372296895563400424511684383696686851260912423176850239715693094162674048861335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1798945805077382323544491046806999031254809328252780745799307988791783251164317479096499005987787820660676619734913539668446679643265430850199283867953643126784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (20987701059236127108019062212748322031306108829615775367658593202570804596917037256125821736524191241041227230240657962798544595838096693252324978459459169812480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1235201799180651755195241008664328788915662110652598681770507449055966498405016750565146517049195892194859545306341555077141273955947429848 : Int) * 1798945805077382323544491046806999031254809328252780745799307988791783251164317479096499005987787820660676619734913539668446679643265430850199283867953643126784 - (333306251412218881070543113197826211562214294912725741225613282964696409696379694186708997202158724364351027451250631088178498941522830007342759623713 : Int) * 3624797509955717248705026899443095199744449468930877266592803372296895563400424511684383696686851260912423176850239715693094162674048861335) * (20987701059236127108019062212748322031306108829615775367658593202570804596917037256125821736524191241041227230240657962798544595838096693252324978459459169812480 : Int) = (-7151860497566422227135176653209266052091222280916900552565341201335290916414382016787015981330428477566093064198169706411443271611679443370725890079672956468609 : Int) * 3624797509955717248705026899443095199744449468930877266592803372296895563400424511684383696686851260912423176850239715693094162674048861335 * 1798945805077382323544491046806999031254809328252780745799307988791783251164317479096499005987787820660676619734913539668446679643265430850199283867953643126784 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082F04LogY) * q11EdgeS004G004082F04LogP6) / ((1 : Rat) - (q11EdgeS004G004082F04LogY ^ 2))))) = N3.frac (-7151860497566422227135176653209266052091222280916900552565341201335290916414382016787015981330428477566093064198169706411443271611679443370725890079672956468609) (20987701059236127108019062212748322031306108829615775367658593202570804596917037256125821736524191241041227230240657962798544595838096693252324978459459169812480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G004082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (20987701059236127108019062212748322031306108829615775367658593202570804596917037256125821736524191241041227230240657962798544595838096693252324978459459169812480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2001543146060574255754381390833694651728258974992349182859286613709526500407890058147985623981875537971613619827333256034712276061830205273849962087579648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7151860497566422227135176653209266052091222280916900552565341201335290916414382016787015981330428477566093064198169706411443271611679443370725890079672956468609 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 20987701059236127108019062212748322031306108829615775367658593202570804596917037256125821736524191241041227230240657962798544595838096693252324978459459169812480) * (2001543146060574255754381390833694651728258974992349182859286613709526500407890058147985623981875537971613619827333256034712276061830205273849962087579648000000000000000000000 : Int) = (7642129363660867033818003133377451112576310653859547895481076022553175760029292796199076531768606955636310914374164036491561892582149018032392140725513661148460311300770030671 : Int) * 20987701059236127108019062212748322031306108829615775367658593202570804596917037256125821736524191241041227230240657962798544595838096693252324978459459169812480 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082F04LogY) * q11EdgeS004G004082F04LogP6) / ((1 : Rat) - (q11EdgeS004G004082F04LogY ^ 2))))) + ((q11EdgeS004G004082F04LogK : Rat) * L2.lo)) = N3.frac (7642129363660867033818003133377451112576310653859547895481076022553175760029292796199076531768606955636310914374164036491561892582149018032392140725513661148460311300770030671) (2001543146060574255754381390833694651728258974992349182859286613709526500407890058147985623981875537971613619827333256034712276061830205273849962087579648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3624797509955717248705026899443095199744449468930877266592803372296895563400424511684383696686851260912423176850239715693094162674048861335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1798945805077382323544491046806999031254809328252780745799307988791783251164317479096499005987787820660676619734913539668446679643265430850199283867953643126784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (62963103177708381324057186638244966093918326488847326102975779607712413790751111768377465209572573723123681690721973888395633787514290079756974935378377509437440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1235201799180651755195241008664328788915662110652598681770507449055966498405016750565146517049195892194859545306341555077141273955947429848 : Int) * 1798945805077382323544491046806999031254809328252780745799307988791783251164317479096499005987787820660676619734913539668446679643265430850199283867953643126784 + (333306251412218881070543113197826211562214294912725741225613282964696409696379694186708997202158724364351027451250631088178498941522830007342759623713 : Int) * 3624797509955717248705026899443095199744449468930877266592803372296895563400424511684383696686851260912423176850239715693094162674048861335) * (62963103177708381324057186638244966093918326488847326102975779607712413790751111768377465209572573723123681690721973888395633787514290079756974935378377509437440 : Int) = (-21455581469367829082550208284689780232425832033395701013805221718212942941714397371614469350921655628547168487089937197646785638662543404205579569725025695745917 : Int) * 3624797509955717248705026899443095199744449468930877266592803372296895563400424511684383696686851260912423176850239715693094162674048861335 * 1798945805077382323544491046806999031254809328252780745799307988791783251164317479096499005987787820660676619734913539668446679643265430850199283867953643126784 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F04LogY) * q11EdgeS004G004082F04LogP6) / ((1 : Rat) - (q11EdgeS004G004082F04LogY ^ 2))))) = N3.frac (-21455581469367829082550208284689780232425832033395701013805221718212942941714397371614469350921655628547168487089937197646785638662543404205579569725025695745917) (62963103177708381324057186638244966093918326488847326102975779607712413790751111768377465209572573723123681690721973888395633787514290079756974935378377509437440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (62963103177708381324057186638244966093918326488847326102975779607712413790751111768377465209572573723123681690721973888395633787514290079756974935378377509437440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (782001787743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (62963103177708381324057186638244966093918326488847326102975779607712413790751111768377465209572573723123681690721973888395633787514290079756974935378377509437440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-21455581469367829082550208284689780232425832033395701013805221718212942941714397371614469350921655628547168487089937197646785638662543404205579569725025695745917 : Int) * 782001787743 + (1 : Int) * 62963103177708381324057186638244966093918326488847326102975779607712413790751111768377465209572573723123681690721973888395633787514290079756974935378377509437440) * (62963103177708381324057186638244966093918326488847326102975779607712413790751111768377465209572573723123681690721973888395633787514290079756974935378377509437440 : Int) = (-21455581469287313789408192077865512265672689732972372700778854695953970684315584002223239585981625191175380283291516662492055210574108708956210131251510440019837 : Int) * 62963103177708381324057186638244966093918326488847326102975779607712413790751111768377465209572573723123681690721973888395633787514290079756974935378377509437440 * 782001787743 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F04LogY) * q11EdgeS004G004082F04LogP6) / ((1 : Rat) - (q11EdgeS004G004082F04LogY ^ 2))))) + ((q11EdgeS004G004082F04LogUp - q11EdgeS004G004082F04LogDown) / q11EdgeS004G004082F04LogDown)) = N3.frac (-21455581469287313789408192077865512265672689732972372700778854695953970684315584002223239585981625191175380283291516662492055210574108708956210131251510440019837) (62963103177708381324057186638244966093918326488847326102975779607712413790751111768377465209572573723123681690721973888395633787514290079756974935378377509437440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G004082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (62963103177708381324057186638244966093918326488847326102975779607712413790751111768377465209572573723123681690721973888395633787514290079756974935378377509437440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6004629438181722767263144172501083955184776924977047548577859841128579501223670174443956871945626613914840859481999768104136828185490615821549886262738944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-21455581469287313789408192077865512265672689732972372700778854695953970684315584002223239585981625191175380283291516662492055210574108708956210131251510440019837 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 62963103177708381324057186638244966093918326488847326102975779607712413790751111768377465209572573723123681690721973888395633787514290079756974935378377509437440) * (6004629438181722767263144172501083955184776924977047548577859841128579501223670174443956871945626613914840859481999768104136828185490615821549886262738944000000000000000000000 : Int) = (22926388093215338918491126070819889212910637458329265363220178795788436011695832101612221626475155937722413473232701374142293623608765232701907156211326651805569594486976369427 : Int) * 62963103177708381324057186638244966093918326488847326102975779607712413790751111768377465209572573723123681690721973888395633787514290079756974935378377509437440 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F04LogY) * q11EdgeS004G004082F04LogP6) / ((1 : Rat) - (q11EdgeS004G004082F04LogY ^ 2))))) + ((q11EdgeS004G004082F04LogUp - q11EdgeS004G004082F04LogDown) / q11EdgeS004G004082F04LogDown)) + ((q11EdgeS004G004082F04LogK : Rat) * L2.hi)) = N3.frac (22926388093215338918491126070819889212910637458329265363220178795788436011695832101612221626475155937722413473232701374142293623608765232701907156211326651805569594486976369427) (6004629438181722767263144172501083955184776924977047548577859841128579501223670174443956871945626613914840859481999768104136828185490615821549886262738944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2001543146060574255754381390833694651728258974992349182859286613709526500407890058147985623981875537971613619827333256034712276061830205273849962087579648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4198065933702 : Int) * 2001543146060574255754381390833694651728258974992349182859286613709526500407890058147985623981875537971613619827333256034712276061830205273849962087579648000000000000000000000 ≤ (7642129363660867033818003133377451112576310653859547895481076022553175760029292796199076531768606955636310914374164036491561892582149018032392140725513661148460311300770030671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1903748750908605426041987092684330211644562793245220097332805680872218984170921760956196527680345223158210565995663273221122431044193648806431104656389578441344345308655517696 rfl
  have hInt115 : (7642129363660867033818003133377451112576310653859547895481076022553175760029292796199076531768606955636310914374164036491561892582149018032392140725513661148460311300770030671 : Int) * 1099511627776 < ((4198065933702 : Int)+1) * 2001543146060574255754381390833694651728258974992349182859286613709526500407890058147985623981875537971613619827333256034712276061830205273849962087579648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97794395151968829712394298149364440083696181747129085526480932837307516236968297191789096301530314813403053831669982813589845017636556467418857431190069558655654691344482303 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082F04LogY) * q11EdgeS004G004082F04LogP6) / ((1 : Rat) - (q11EdgeS004G004082F04LogY ^ 2))))) + ((q11EdgeS004G004082F04LogK : Rat) * L2.lo))) = N3.frac (4198065933702) 1099511627776 := root129_rdn_cert (4198065933702 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6004629438181722767263144172501083955184776924977047548577859841128579501223670174443956871945626613914840859481999768104136828185490615821549886262738944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4198065934112 : Int)-1) * 6004629438181722767263144172501083955184776924977047548577859841128579501223670174443956871945626613914840859481999768104136828185490615821549886262738944000000000000000000000 < (22926388093215338918491126070819889212910637458329265363220178795788436011695832101612221626475155937722413473232701374142293623608765232701907156211326651805569594486976369427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4738997643914220464778309920543423472482644637098845286418612273828329817608708817954361362974176626189844640526700800340549103789904948167904258496075513227623581127490404351 rfl
  have hInt119 : (22926388093215338918491126070819889212910637458329265363220178795788436011695832101612221626475155937722413473232701374142293623608765232701907156211326651805569594486976369427 : Int) * 1099511627776 ≤ (4198065934112 : Int) * 6004629438181722767263144172501083955184776924977047548577859841128579501223670174443956871945626613914840859481999768104136828185490615821549886262738944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1265631794267502302484834251957660482702132287878202262159247567300249683614961356489595508971449987724996218955298967763587724395585667653645627766663430772376418872509595648 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F04LogY) * q11EdgeS004G004082F04LogP6) / ((1 : Rat) - (q11EdgeS004G004082F04LogY ^ 2))))) + ((q11EdgeS004G004082F04LogUp - q11EdgeS004G004082F04LogDown) / q11EdgeS004G004082F04LogDown)) + ((q11EdgeS004G004082F04LogK : Rat) * L2.hi))) = N3.frac (4198065934112) 1099511627776 := root129_rup_cert (4198065934112 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G004082F04LogPositive.lo = N3.frac (2099032966851) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G004082F04LogPositive.hi = N3.frac (131189560441) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4198065933702 : Int) * 549755813888 = (2099032966851 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G004082F04LogY) * q11EdgeS004G004082F04LogP6) / ((1 : Rat) - (q11EdgeS004G004082F04LogY ^ 2))))) + ((q11EdgeS004G004082F04LogK : Rat) * L2.lo))) = q11EdgeS004G004082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4198065934112 : Int) * 34359738368 = (131189560441 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G004082F04LogY * q11EdgeS004G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G004082F04LogY) * q11EdgeS004G004082F04LogP6) / ((1 : Rat) - (q11EdgeS004G004082F04LogY ^ 2))))) + ((q11EdgeS004G004082F04LogUp - q11EdgeS004G004082F04LogDown) / q11EdgeS004G004082F04LogDown)) + ((q11EdgeS004G004082F04LogK : Rat) * L2.hi))) = q11EdgeS004G004082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G004082F04LogValue : QI := ⟨((2099032966851 : Rat) / 549755813888), ((131189560441 : Rat) / 34359738368)⟩
theorem q11EdgeS004G004082F04LogValue_exact : logI q11EdgeS004G004082F04LogArgument = q11EdgeS004G004082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G004082F04LogArgument q11EdgeS004G004082F04LogK q11EdgeS004G004082F04LogPositive q11EdgeS004G004082F04LogValue q11EdgeS004G004082F04LogK_exact q11EdgeS004G004082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F04LogArgument = N3.frac (5169720851455594477085067301876432232187001) (113574072767962942699154789179200025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (113574072767962942699154789179200025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113574072767962942699154789179200024999999 rfl
  have hInt7 : (0 : Int) * 113574072767962942699154789179200025000000 < (5169720851455594477085067301876432232187001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5169720851455594477085067301876432232187000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G004082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082F04LogPositive.lo = N3.frac (2099032966851) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G004082F04LogPositive.hi = N3.frac (131189560441) (34359738368) := rfl
  have hBridge11 : q11EdgeS004G004082F04LogValue.lo = N3.frac (2099032966851) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G004082F04LogValue.hi = N3.frac (131189560441) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2099032966851 : Int) * 549755813888 = (2099032966851 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G004082F04LogPositive.lo = q11EdgeS004G004082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (131189560441 : Int) * 34359738368 = (131189560441 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS004G004082F04LogPositive.hi = q11EdgeS004G004082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G004082F04AtanMagnitude : Rat := ((2264852837803696437749 : Rat) / 200405774737500000000)
def q11EdgeS004G004082F04AtanReduced : Rat := ((200405774737500000000 : Rat) / 2264852837803696437749)
def q11EdgeS004G004082F04AtanRatio : Rat := ((200405774737500000000 : Rat) / 2264852837803696437749)
def q11EdgeS004G004082F04AtanDown : Rat := ((97290418131 : Rat) / 1099511627776)
def q11EdgeS004G004082F04AtanUp : Rat := ((24322604533 : Rat) / 274877906944)
def q11EdgeS004G004082F04AtanIndex : Nat := 0
theorem q11EdgeS004G004082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G004082F04AtanArgument = q11EdgeS004G004082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G004082F04AtanArgument = N3.frac (2264852837803696437749) (200405774737500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt5 : (0 : Int) * 200405774737500000000 ≤ (2264852837803696437749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2264852837803696437749 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G004082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G004082F04AtanMagnitude = N3.frac (2264852837803696437749) (200405774737500000000) := rfl
  have hInt8 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2264852837803696437749 : Int) * 200405774737500000000 = (2264852837803696437749 : Int) * 200405774737500000000 := rfl
  have hBridge11 : q11EdgeS004G004082F04AtanArgument = q11EdgeS004G004082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G004082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G004082F04AtanMagnitude = q11EdgeS004G004082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G004082F04AtanMagnitude = N3.frac (2264852837803696437749) (200405774737500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt5 : (1 : Int) * 200405774737500000000 < (2264852837803696437749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2064447063066196437748 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G004082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (200405774737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2264852837803696437749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2264852837803696437749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 200405774737500000000 * (2264852837803696437749 : Int) = (200405774737500000000 : Int) * 1 * (2264852837803696437749 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G004082F04AtanMagnitude) = N3.frac (200405774737500000000) (2264852837803696437749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G004082F04AtanReduced = N3.frac (200405774737500000000) (2264852837803696437749) := rfl
  have hInt14 : (2264852837803696437749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2264852837803696437749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (200405774737500000000 : Int) * 2264852837803696437749 = (200405774737500000000 : Int) * 2264852837803696437749 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G004082F04AtanMagnitude) = q11EdgeS004G004082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G004082F04AtanIndex_exact : atIdx q11EdgeS004G004082F04AtanReduced = q11EdgeS004G004082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G004082F04AtanReduced = N3.frac (200405774737500000000) (2264852837803696437749) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2264852837803696437749 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2264852837803696437748 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (200405774737500000000 : Int) * 8 < (1 : Int) * 2264852837803696437749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 661606639903696437748 rfl
  have hBridge13 : q11EdgeS004G004082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G004082F04AtanIndex]
theorem q11EdgeS004G004082F04AtanRatio_exact : (q11EdgeS004G004082F04AtanReduced - (q11EdgeS004G004082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G004082F04AtanReduced * ((q11EdgeS004G004082F04AtanIndex : Rat) / 4)) = q11EdgeS004G004082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G004082F04AtanReduced = N3.frac (200405774737500000000) (2264852837803696437749) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G004082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G004082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G004082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G004082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2264852837803696437749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2264852837803696437749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((200405774737500000000 : Int) * 1 - (0 : Int) * 2264852837803696437749) * (2264852837803696437749 : Int) = (200405774737500000000 : Int) * 2264852837803696437749 * 1 := rfl
  have hBridge16 : (q11EdgeS004G004082F04AtanReduced - ((q11EdgeS004G004082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (200405774737500000000) (2264852837803696437749) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2264852837803696437749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (200405774737500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2264852837803696437749 * 1 := rfl
  have hBridge22 : (q11EdgeS004G004082F04AtanReduced * ((q11EdgeS004G004082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G004082F04AtanReduced * ((q11EdgeS004G004082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2264852837803696437749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2264852837803696437749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (200405774737500000000 : Int) * 1 * (2264852837803696437749 : Int) = (200405774737500000000 : Int) * 2264852837803696437749 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082F04AtanReduced - ((q11EdgeS004G004082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082F04AtanReduced * ((q11EdgeS004G004082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (200405774737500000000) (2264852837803696437749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G004082F04AtanRatio = N3.frac (200405774737500000000) (2264852837803696437749) := rfl
  have hInt35 : (2264852837803696437749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2264852837803696437749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200405774737500000000 : Int) * 2264852837803696437749 = (200405774737500000000 : Int) * 2264852837803696437749 := rfl
  have hBridge38 : ((q11EdgeS004G004082F04AtanReduced - ((q11EdgeS004G004082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G004082F04AtanReduced * ((q11EdgeS004G004082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G004082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G004082F04AtanDown_exact : rdn q11EdgeS004G004082F04AtanRatio = q11EdgeS004G004082F04AtanDown := by
  have hBridge1 : q11EdgeS004G004082F04AtanRatio = N3.frac (200405774737500000000) (2264852837803696437749) := rfl
  have hInt2 : 0 < (2264852837803696437749 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (97290418131 : Int) * 2264852837803696437749 ≤ (200405774737500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2235453982804577572881 rfl
  have hInt4 : (200405774737500000000 : Int) * 1099511627776 < ((97290418131 : Int)+1) * 2264852837803696437749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29398854999118864867 rfl
  have hBridge5 : (rdn q11EdgeS004G004082F04AtanRatio) = N3.frac (97290418131) 1099511627776 := root129_rdn_cert (97290418131 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082F04AtanDown = N3.frac (97290418131) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97290418131 : Int) * 1099511627776 = (97290418131 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G004082F04AtanRatio) = q11EdgeS004G004082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G004082F04AtanUp_exact : rup q11EdgeS004G004082F04AtanRatio = q11EdgeS004G004082F04AtanUp := by
  have hBridge1 : q11EdgeS004G004082F04AtanRatio = N3.frac (200405774737500000000) (2264852837803696437749) := rfl
  have hInt2 : 0 < (2264852837803696437749 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((97290418132 : Int)-1) * 2264852837803696437749 < (200405774737500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2235453982804577572880 rfl
  have hInt4 : (200405774737500000000 : Int) * 1099511627776 ≤ (97290418132 : Int) * 2264852837803696437749 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29398854999118864868 rfl
  have hBridge5 : (rup q11EdgeS004G004082F04AtanRatio) = N3.frac (97290418132) 1099511627776 := root129_rup_cert (97290418132 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G004082F04AtanUp = N3.frac (24322604533) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97290418132 : Int) * 274877906944 = (24322604533 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G004082F04AtanRatio) = q11EdgeS004G004082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G004082F04AtanH0 : Rat := ((991583677681321666348766241868841738427532664536242474830516097167519877858277593796401292998506672356436784540286120540357 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G004082F04AtanH1 : Rat := ((818513248989087780605931944567214396263070056346903706960540891701152055276761241051371601384684169 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G004082F04AtanH2 : Rat := ((135290972274304231917214568027189875089290643516432242549176002522554197877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G004082F04AtanH3 : Rat := ((15979243972050407031773898867973521050312164793975 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G004082F04AtanH4 : Rat := ((13212995186619977599969487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G004082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G004082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G004082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G004082F04AtanP1 : Rat := ((9465425460104813533161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G004082F04AtanP2 : Rat := ((89594279140800420970680353234853692046651921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G004082F04AtanP3 : Rat := ((848047970859069922382355904542470661085891131863623693080757852281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G004082F04AtanP4 : Rat := ((8027134854759665419353931320604872203467491565498756594764654956759841773661065732990241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G004082F04AtanP5 : Rat := ((75980246625936891606721449383261498206415430241683495336814159463679438031284079696636126262515233396742881801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G004082F04AtanP6 : Rat := ((719185360878185908266830108871539044166171410787077575743450795558962857786849311206374504323681071271539077879853218171039816902961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G004082F04AtanH6_exact : hsum (-q11EdgeS004G004082F04AtanDown ^ 2) 6 0 = q11EdgeS004G004082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G004082F04AtanDown = N3.frac (97290418131) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97290418131 : Int) * (97290418131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9465425460104813533161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F04AtanDown ^ 2) = (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) := pow_two q11EdgeS004G004082F04AtanDown
  have hBridge8 : (q11EdgeS004G004082F04AtanDown ^ 2) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F04AtanDown ^ 2)) = N3.frac (-9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G004082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G004082F04AtanH5_exact : hsum (-q11EdgeS004G004082F04AtanDown ^ 2) 5 1 = q11EdgeS004G004082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G004082F04AtanDown = N3.frac (97290418131) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97290418131 : Int) * (97290418131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9465425460104813533161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F04AtanDown ^ 2) = (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) := pow_two q11EdgeS004G004082F04AtanDown
  have hBridge8 : (q11EdgeS004G004082F04AtanDown ^ 2) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F04AtanDown ^ 2)) = N3.frac (-9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9465425460104813533161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F04AtanDown ^ 2)) * q11EdgeS004G004082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082F04AtanDown ^ 2)) * q11EdgeS004G004082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G004082F04AtanDown ^ 2)) * q11EdgeS004G004082F04AtanH6)) = q11EdgeS004G004082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F04AtanDown ^ 2) 5 0 q11EdgeS004G004082F04AtanH6 q11EdgeS004G004082F04AtanH5 q11EdgeS004G004082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_188d8cd09c7ca770 : q11EdgeS004G004082F04AtanH4 = N3.frac (13212995186619977599969487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F04AtanH4_exact : hsum (-q11EdgeS004G004082F04AtanDown ^ 2) 4 2 = q11EdgeS004G004082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G004082F04AtanDown = N3.frac (97290418131) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97290418131 : Int) * (97290418131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9465425460104813533161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F04AtanDown ^ 2) = (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) := pow_two q11EdgeS004G004082F04AtanDown
  have hBridge8 : (q11EdgeS004G004082F04AtanDown ^ 2) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F04AtanDown ^ 2)) = N3.frac (-9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F04AtanH4 = N3.frac (13212995186619977599969487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_188d8cd09c7ca770
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9465425460104813533161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9465425460104813533161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F04AtanDown ^ 2)) * q11EdgeS004G004082F04AtanH5) = N3.frac (-9465425460104813533161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9465425460104813533161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13212995186619977599969487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082F04AtanDown ^ 2)) * q11EdgeS004G004082F04AtanH5)) = N3.frac (13212995186619977599969487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13212995186619977599969487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13212995186619977599969487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G004082F04AtanDown ^ 2)) * q11EdgeS004G004082F04AtanH5)) = q11EdgeS004G004082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F04AtanDown ^ 2) 4 1 q11EdgeS004G004082F04AtanH5 q11EdgeS004G004082F04AtanH4 q11EdgeS004G004082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_60b6ff6e76d13589 : q11EdgeS004G004082F04AtanH3 = N3.frac (15979243972050407031773898867973521050312164793975) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F04AtanH3_exact : hsum (-q11EdgeS004G004082F04AtanDown ^ 2) 3 3 = q11EdgeS004G004082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G004082F04AtanDown = N3.frac (97290418131) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97290418131 : Int) * (97290418131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9465425460104813533161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F04AtanDown ^ 2) = (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) := pow_two q11EdgeS004G004082F04AtanDown
  have hBridge8 : (q11EdgeS004G004082F04AtanDown ^ 2) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F04AtanDown ^ 2)) = N3.frac (-9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F04AtanH3 = N3.frac (15979243972050407031773898867973521050312164793975) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60b6ff6e76d13589
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F04AtanH4 = N3.frac (13212995186619977599969487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_188d8cd09c7ca770
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9465425460104813533161 : Int) * (13212995186619977599969487 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13896291227075009780947755986513166557584739823 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F04AtanDown ^ 2)) * q11EdgeS004G004082F04AtanH4) = N3.frac (-13896291227075009780947755986513166557584739823) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13896291227075009780947755986513166557584739823 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15979243972050407031773898867973521050312164793975 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082F04AtanDown ^ 2)) * q11EdgeS004G004082F04AtanH4)) = N3.frac (15979243972050407031773898867973521050312164793975) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15979243972050407031773898867973521050312164793975 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15979243972050407031773898867973521050312164793975 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G004082F04AtanDown ^ 2)) * q11EdgeS004G004082F04AtanH4)) = q11EdgeS004G004082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F04AtanDown ^ 2) 3 2 q11EdgeS004G004082F04AtanH4 q11EdgeS004G004082F04AtanH3 q11EdgeS004G004082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fd40af722776a04b : q11EdgeS004G004082F04AtanH2 = N3.frac (135290972274304231917214568027189875089290643516432242549176002522554197877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F04AtanH2_exact : hsum (-q11EdgeS004G004082F04AtanDown ^ 2) 2 4 = q11EdgeS004G004082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G004082F04AtanDown = N3.frac (97290418131) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97290418131 : Int) * (97290418131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9465425460104813533161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F04AtanDown ^ 2) = (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) := pow_two q11EdgeS004G004082F04AtanDown
  have hBridge8 : (q11EdgeS004G004082F04AtanDown ^ 2) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F04AtanDown ^ 2)) = N3.frac (-9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F04AtanH2 = N3.frac (135290972274304231917214568027189875089290643516432242549176002522554197877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fd40af722776a04b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F04AtanH3 = N3.frac (15979243972050407031773898867973521050312164793975) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60b6ff6e76d13589
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9465425460104813533161 : Int) * (15979243972050407031773898867973521050312164793975 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-151250342726272292139867906002970125885123308598083445237534995395504975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F04AtanDown ^ 2)) * q11EdgeS004G004082F04AtanH3) = N3.frac (-151250342726272292139867906002970125885123308598083445237534995395504975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-151250342726272292139867906002970125885123308598083445237534995395504975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135290972274304231917214568027189875089290643516432242549176002522554197877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082F04AtanDown ^ 2)) * q11EdgeS004G004082F04AtanH3)) = N3.frac (135290972274304231917214568027189875089290643516432242549176002522554197877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135290972274304231917214568027189875089290643516432242549176002522554197877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135290972274304231917214568027189875089290643516432242549176002522554197877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G004082F04AtanDown ^ 2)) * q11EdgeS004G004082F04AtanH3)) = q11EdgeS004G004082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F04AtanDown ^ 2) 2 3 q11EdgeS004G004082F04AtanH3 q11EdgeS004G004082F04AtanH2 q11EdgeS004G004082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7758f1cff85b12c4 : q11EdgeS004G004082F04AtanH1 = N3.frac (818513248989087780605931944567214396263070056346903706960540891701152055276761241051371601384684169) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F04AtanH1_exact : hsum (-q11EdgeS004G004082F04AtanDown ^ 2) 1 5 = q11EdgeS004G004082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G004082F04AtanDown = N3.frac (97290418131) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97290418131 : Int) * (97290418131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9465425460104813533161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F04AtanDown ^ 2) = (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) := pow_two q11EdgeS004G004082F04AtanDown
  have hBridge8 : (q11EdgeS004G004082F04AtanDown ^ 2) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F04AtanDown ^ 2)) = N3.frac (-9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F04AtanH1 = N3.frac (818513248989087780605931944567214396263070056346903706960540891701152055276761241051371601384684169) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7758f1cff85b12c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F04AtanH2 = N3.frac (135290972274304231917214568027189875089290643516432242549176002522554197877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fd40af722776a04b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9465425460104813533161 : Int) * (135290972274304231917214568027189875089290643516432242549176002522554197877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1280586613487533705383804102687722619657061586802536489690042436800846382928456902489600695299197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F04AtanDown ^ 2)) * q11EdgeS004G004082F04AtanH2) = N3.frac (-1280586613487533705383804102687722619657061586802536489690042436800846382928456902489600695299197) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1280586613487533705383804102687722619657061586802536489690042436800846382928456902489600695299197 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818513248989087780605931944567214396263070056346903706960540891701152055276761241051371601384684169 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082F04AtanDown ^ 2)) * q11EdgeS004G004082F04AtanH2)) = N3.frac (818513248989087780605931944567214396263070056346903706960540891701152055276761241051371601384684169) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818513248989087780605931944567214396263070056346903706960540891701152055276761241051371601384684169 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818513248989087780605931944567214396263070056346903706960540891701152055276761241051371601384684169 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G004082F04AtanDown ^ 2)) * q11EdgeS004G004082F04AtanH2)) = q11EdgeS004G004082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F04AtanDown ^ 2) 1 4 q11EdgeS004G004082F04AtanH2 q11EdgeS004G004082F04AtanH1 q11EdgeS004G004082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_96dd7ce65f834244 : q11EdgeS004G004082F04AtanH0 = N3.frac (991583677681321666348766241868841738427532664536242474830516097167519877858277593796401292998506672356436784540286120540357) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F04AtanH0_exact : hsum (-q11EdgeS004G004082F04AtanDown ^ 2) 0 6 = q11EdgeS004G004082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G004082F04AtanDown = N3.frac (97290418131) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97290418131 : Int) * (97290418131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9465425460104813533161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G004082F04AtanDown ^ 2) = (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) := pow_two q11EdgeS004G004082F04AtanDown
  have hBridge8 : (q11EdgeS004G004082F04AtanDown ^ 2) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G004082F04AtanDown ^ 2)) = N3.frac (-9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G004082F04AtanH0 = N3.frac (991583677681321666348766241868841738427532664536242474830516097167519877858277593796401292998506672356436784540286120540357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96dd7ce65f834244
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G004082F04AtanH1 = N3.frac (818513248989087780605931944567214396263070056346903706960540891701152055276761241051371601384684169) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7758f1cff85b12c4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9465425460104813533161 : Int) * (818513248989087780605931944567214396263070056346903706960540891701152055276761241051371601384684169 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2582525382138140668762639352317833189404065703008577609287755100629456618206266136012168014346392746385936669221664409403 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G004082F04AtanDown ^ 2)) * q11EdgeS004G004082F04AtanH1) = N3.frac (-2582525382138140668762639352317833189404065703008577609287755100629456618206266136012168014346392746385936669221664409403) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2582525382138140668762639352317833189404065703008577609287755100629456618206266136012168014346392746385936669221664409403 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991583677681321666348766241868841738427532664536242474830516097167519877858277593796401292998506672356436784540286120540357 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082F04AtanDown ^ 2)) * q11EdgeS004G004082F04AtanH1)) = N3.frac (991583677681321666348766241868841738427532664536242474830516097167519877858277593796401292998506672356436784540286120540357) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991583677681321666348766241868841738427532664536242474830516097167519877858277593796401292998506672356436784540286120540357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991583677681321666348766241868841738427532664536242474830516097167519877858277593796401292998506672356436784540286120540357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G004082F04AtanDown ^ 2)) * q11EdgeS004G004082F04AtanH1)) = q11EdgeS004G004082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G004082F04AtanDown ^ 2) 0 5 q11EdgeS004G004082F04AtanH1 q11EdgeS004G004082F04AtanH0 q11EdgeS004G004082F04AtanH1_exact hBridge33
theorem q11EdgeS004G004082F04AtanP0_exact : (q11EdgeS004G004082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G004082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G004082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G004082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6a6cefdc008c9088 : q11EdgeS004G004082F04AtanP1 = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G004082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F04AtanP1_exact : (q11EdgeS004G004082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G004082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G004082F04AtanP1 = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a6cefdc008c9088
  have hBridge2 : q11EdgeS004G004082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G004082F04AtanDown = N3.frac (97290418131) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97290418131 : Int) * (97290418131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9465425460104813533161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F04AtanDown ^ 2) = (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) := pow_two q11EdgeS004G004082F04AtanDown
  have hBridge10 : (q11EdgeS004G004082F04AtanDown ^ 2) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9465425460104813533161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9465425460104813533161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F04AtanP0 * (q11EdgeS004G004082F04AtanDown ^ 2)) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9465425460104813533161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9465425460104813533161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F04AtanP0 * (q11EdgeS004G004082F04AtanDown ^ 2)) = q11EdgeS004G004082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F04AtanDown ^ 2) 0 q11EdgeS004G004082F04AtanP0 q11EdgeS004G004082F04AtanP1 q11EdgeS004G004082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c03af394f6b6b412 : q11EdgeS004G004082F04AtanP2 = N3.frac (89594279140800420970680353234853692046651921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G004082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F04AtanP2_exact : (q11EdgeS004G004082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G004082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G004082F04AtanP2 = N3.frac (89594279140800420970680353234853692046651921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c03af394f6b6b412
  have hBridge2 : q11EdgeS004G004082F04AtanP1 = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a6cefdc008c9088
  have hBridge3 : q11EdgeS004G004082F04AtanDown = N3.frac (97290418131) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97290418131 : Int) * (97290418131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9465425460104813533161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F04AtanDown ^ 2) = (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) := pow_two q11EdgeS004G004082F04AtanDown
  have hBridge10 : (q11EdgeS004G004082F04AtanDown ^ 2) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9465425460104813533161 : Int) * (9465425460104813533161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (89594279140800420970680353234853692046651921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F04AtanP1 * (q11EdgeS004G004082F04AtanDown ^ 2)) = N3.frac (89594279140800420970680353234853692046651921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89594279140800420970680353234853692046651921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (89594279140800420970680353234853692046651921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F04AtanP1 * (q11EdgeS004G004082F04AtanDown ^ 2)) = q11EdgeS004G004082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F04AtanDown ^ 2) 1 q11EdgeS004G004082F04AtanP1 q11EdgeS004G004082F04AtanP2 q11EdgeS004G004082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_016c2c233140f7f1 : q11EdgeS004G004082F04AtanP3 = N3.frac (848047970859069922382355904542470661085891131863623693080757852281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G004082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F04AtanP3_exact : (q11EdgeS004G004082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G004082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G004082F04AtanP3 = N3.frac (848047970859069922382355904542470661085891131863623693080757852281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_016c2c233140f7f1
  have hBridge2 : q11EdgeS004G004082F04AtanP2 = N3.frac (89594279140800420970680353234853692046651921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c03af394f6b6b412
  have hBridge3 : q11EdgeS004G004082F04AtanDown = N3.frac (97290418131) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97290418131 : Int) * (97290418131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9465425460104813533161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F04AtanDown ^ 2) = (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) := pow_two q11EdgeS004G004082F04AtanDown
  have hBridge10 : (q11EdgeS004G004082F04AtanDown ^ 2) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89594279140800420970680353234853692046651921 : Int) * (9465425460104813533161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (848047970859069922382355904542470661085891131863623693080757852281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F04AtanP2 * (q11EdgeS004G004082F04AtanDown ^ 2)) = N3.frac (848047970859069922382355904542470661085891131863623693080757852281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (848047970859069922382355904542470661085891131863623693080757852281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (848047970859069922382355904542470661085891131863623693080757852281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F04AtanP2 * (q11EdgeS004G004082F04AtanDown ^ 2)) = q11EdgeS004G004082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F04AtanDown ^ 2) 2 q11EdgeS004G004082F04AtanP2 q11EdgeS004G004082F04AtanP3 q11EdgeS004G004082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1dec6b59ab3e68e7 : q11EdgeS004G004082F04AtanP4 = N3.frac (8027134854759665419353931320604872203467491565498756594764654956759841773661065732990241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G004082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F04AtanP4_exact : (q11EdgeS004G004082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G004082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G004082F04AtanP4 = N3.frac (8027134854759665419353931320604872203467491565498756594764654956759841773661065732990241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1dec6b59ab3e68e7
  have hBridge2 : q11EdgeS004G004082F04AtanP3 = N3.frac (848047970859069922382355904542470661085891131863623693080757852281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_016c2c233140f7f1
  have hBridge3 : q11EdgeS004G004082F04AtanDown = N3.frac (97290418131) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97290418131 : Int) * (97290418131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9465425460104813533161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F04AtanDown ^ 2) = (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) := pow_two q11EdgeS004G004082F04AtanDown
  have hBridge10 : (q11EdgeS004G004082F04AtanDown ^ 2) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (848047970859069922382355904542470661085891131863623693080757852281 : Int) * (9465425460104813533161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8027134854759665419353931320604872203467491565498756594764654956759841773661065732990241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F04AtanP3 * (q11EdgeS004G004082F04AtanDown ^ 2)) = N3.frac (8027134854759665419353931320604872203467491565498756594764654956759841773661065732990241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8027134854759665419353931320604872203467491565498756594764654956759841773661065732990241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8027134854759665419353931320604872203467491565498756594764654956759841773661065732990241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F04AtanP3 * (q11EdgeS004G004082F04AtanDown ^ 2)) = q11EdgeS004G004082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F04AtanDown ^ 2) 3 q11EdgeS004G004082F04AtanP3 q11EdgeS004G004082F04AtanP4 q11EdgeS004G004082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4edc001bc6af0aed : q11EdgeS004G004082F04AtanP5 = N3.frac (75980246625936891606721449383261498206415430241683495336814159463679438031284079696636126262515233396742881801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G004082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F04AtanP5_exact : (q11EdgeS004G004082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G004082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G004082F04AtanP5 = N3.frac (75980246625936891606721449383261498206415430241683495336814159463679438031284079696636126262515233396742881801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4edc001bc6af0aed
  have hBridge2 : q11EdgeS004G004082F04AtanP4 = N3.frac (8027134854759665419353931320604872203467491565498756594764654956759841773661065732990241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1dec6b59ab3e68e7
  have hBridge3 : q11EdgeS004G004082F04AtanDown = N3.frac (97290418131) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97290418131 : Int) * (97290418131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9465425460104813533161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F04AtanDown ^ 2) = (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) := pow_two q11EdgeS004G004082F04AtanDown
  have hBridge10 : (q11EdgeS004G004082F04AtanDown ^ 2) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8027134854759665419353931320604872203467491565498756594764654956759841773661065732990241 : Int) * (9465425460104813533161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (75980246625936891606721449383261498206415430241683495336814159463679438031284079696636126262515233396742881801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F04AtanP4 * (q11EdgeS004G004082F04AtanDown ^ 2)) = N3.frac (75980246625936891606721449383261498206415430241683495336814159463679438031284079696636126262515233396742881801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75980246625936891606721449383261498206415430241683495336814159463679438031284079696636126262515233396742881801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (75980246625936891606721449383261498206415430241683495336814159463679438031284079696636126262515233396742881801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F04AtanP4 * (q11EdgeS004G004082F04AtanDown ^ 2)) = q11EdgeS004G004082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F04AtanDown ^ 2) 4 q11EdgeS004G004082F04AtanP4 q11EdgeS004G004082F04AtanP5 q11EdgeS004G004082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3bff40b3a1c43105 : q11EdgeS004G004082F04AtanP6 = N3.frac (719185360878185908266830108871539044166171410787077575743450795558962857786849311206374504323681071271539077879853218171039816902961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G004082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F04AtanP6_exact : (q11EdgeS004G004082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G004082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G004082F04AtanP6 = N3.frac (719185360878185908266830108871539044166171410787077575743450795558962857786849311206374504323681071271539077879853218171039816902961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3bff40b3a1c43105
  have hBridge2 : q11EdgeS004G004082F04AtanP5 = N3.frac (75980246625936891606721449383261498206415430241683495336814159463679438031284079696636126262515233396742881801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4edc001bc6af0aed
  have hBridge3 : q11EdgeS004G004082F04AtanDown = N3.frac (97290418131) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97290418131 : Int) * (97290418131 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9465425460104813533161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G004082F04AtanDown ^ 2) = (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanDown) := pow_two q11EdgeS004G004082F04AtanDown
  have hBridge10 : (q11EdgeS004G004082F04AtanDown ^ 2) = N3.frac (9465425460104813533161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75980246625936891606721449383261498206415430241683495336814159463679438031284079696636126262515233396742881801 : Int) * (9465425460104813533161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (719185360878185908266830108871539044166171410787077575743450795558962857786849311206374504323681071271539077879853218171039816902961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G004082F04AtanP5 * (q11EdgeS004G004082F04AtanDown ^ 2)) = N3.frac (719185360878185908266830108871539044166171410787077575743450795558962857786849311206374504323681071271539077879853218171039816902961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (719185360878185908266830108871539044166171410787077575743450795558962857786849311206374504323681071271539077879853218171039816902961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (719185360878185908266830108871539044166171410787077575743450795558962857786849311206374504323681071271539077879853218171039816902961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G004082F04AtanP5 * (q11EdgeS004G004082F04AtanDown ^ 2)) = q11EdgeS004G004082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G004082F04AtanDown ^ 2) 5 q11EdgeS004G004082F04AtanP5 q11EdgeS004G004082F04AtanP6 q11EdgeS004G004082F04AtanP5_exact hBridge19
def q11EdgeS004G004082F04AtanSeries : QI := ⟨((1516150957775205937122025744976834871653971555756885797854811117102062263607452047515675758368624569595100334277567458762053145424865064647330467915110214168861 : Rat) / (5005 * 2 ^ 520)), ((1516150957790884165396601906378906230360410093377510294106305985276802167086712295261078746866572176930992947768289998049835450133740891917368690626067525635811 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G004082F04AtanShifted : QI := ⟨((1516150957775205937122025744976834871653971555756885797854811117102062263607452047515675758368624569595100334277567458762053145424865064647330467915110214168861 : Rat) / (5005 * 2 ^ 520)), ((1516150957790884165396601906378906230360410093377510294106305985276802167086712295261078746866572176930992947768289998049835450133740891917368690626067525635811 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G004082F04AtanPositive : QI := ⟨((485778892734324100917951665161801919832205621046738615198518198950533215304233480121840386243087813488316005844668575034235818750795517793188464339421322517351975826540093673 : Rat) / (95462799072265625 * 2 ^ 520)), ((485778892734623139392234348384085390229490120622718428371479980974302269953859419906433245465122473421178786243886161349523136499917407508501950659646156310470544867391545111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G004082F04AtanValue : QI := ⟨((101879446087 : Rat) / 68719476736), ((815035568697 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_dfbede853b192e6e : q11EdgeS004G004082F04AtanSeries.lo = N3.frac (1516150957775205937122025744976834871653971555756885797854811117102062263607452047515675758368624569595100334277567458762053145424865064647330467915110214168861) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0c3d04c33c815c6 : q11EdgeS004G004082F04AtanSeries.hi = N3.frac (1516150957790884165396601906378906230360410093377510294106305985276802167086712295261078746866572176930992947768289998049835450133740891917368690626067525635811) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F04AtanSeries_exact : atser q11EdgeS004G004082F04AtanRatio = q11EdgeS004G004082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G004082F04AtanRatio q11EdgeS004G004082F04AtanDown q11EdgeS004G004082F04AtanUp q11EdgeS004G004082F04AtanH0 q11EdgeS004G004082F04AtanP6 q11EdgeS004G004082F04AtanSeries
    q11EdgeS004G004082F04AtanDown_exact q11EdgeS004G004082F04AtanUp_exact q11EdgeS004G004082F04AtanH0_exact q11EdgeS004G004082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F04AtanDown = N3.frac (97290418131) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G004082F04AtanUp = N3.frac (24322604533) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G004082F04AtanH0 = N3.frac (991583677681321666348766241868841738427532664536242474830516097167519877858277593796401292998506672356436784540286120540357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96dd7ce65f834244
  have hBridge7 : q11EdgeS004G004082F04AtanP6 = N3.frac (719185360878185908266830108871539044166171410787077575743450795558962857786849311206374504323681071271539077879853218171039816902961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3bff40b3a1c43105
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (97290418131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97290418131 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G004082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (97290418131 : Int) * (991583677681321666348766241868841738427532664536242474830516097167519877858277593796401292998506672356436784540286120540357 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (96471590613490517487781139747397091592279583375391585579863154451954233669085875859920453478893756912151153837193593281747200190012767 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanH0) = N3.frac (96471590613490517487781139747397091592279583375391585579863154451954233669085875859920453478893756912151153837193593281747200190012767) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (97290418131 : Int) * (719185360878185908266830108871539044166171410787077575743450795558962857786849311206374504323681071271539077879853218171039816902961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (69969844473532836372031910810052286172418892800892941155614151084756094298781258760357519558228798789098048726837092576766430861538757141985891 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanP6) = N3.frac (69969844473532836372031910810052286172418892800892941155614151084756094298781258760357519558228798789098048726837092576766430861538757141985891) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (69969844473532836372031910810052286172418892800892941155614151084756094298781258760357519558228798789098048726837092576766430861538757141985891 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (69969844473532836372031910810052286172418892800892941155614151084756094298781258760357519558228798789098048726837092576766430861538757141985891 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanP6) / (13 : Rat)) = N3.frac (69969844473532836372031910810052286172418892800892941155614151084756094298781258760357519558228798789098048726837092576766430861538757141985891) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((96471590613490517487781139747397091592279583375391585579863154451954233669085875859920453478893756912151153837193593281747200190012767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (69969844473532836372031910810052286172418892800892941155614151084756094298781258760357519558228798789098048726837092576766430861538757141985891 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1516150957775205937122025744976834871653971555756885797854811117102062263607452047515675758368624569595100334277567458762053145424865064647330467915110214168861 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanH0) - ((q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanP6) / (13 : Rat))) = N3.frac (1516150957775205937122025744976834871653971555756885797854811117102062263607452047515675758368624569595100334277567458762053145424865064647330467915110214168861) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((96471590613490517487781139747397091592279583375391585579863154451954233669085875859920453478893756912151153837193593281747200190012767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (69969844473532836372031910810052286172418892800892941155614151084756094298781258760357519558228798789098048726837092576766430861538757141985891 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1516150957775259813902270365260841336225295296017238560402267804666752086503787309708285819937870044885160170452635064259572809986149174799093852758109543304931 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanH0) + ((q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanP6) / (13 : Rat))) = N3.frac (1516150957775259813902270365260841336225295296017238560402267804666752086503787309708285819937870044885160170452635064259572809986149174799093852758109543304931) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24322604533 : Int) * 1099511627776 - (97290418131 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G004082F04AtanUp - q11EdgeS004G004082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1516150957775259813902270365260841336225295296017238560402267804666752086503787309708285819937870044885160170452635064259572809986149174799093852758109543304931 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1516150957790884165396601906378906230360410093377510294106305985276802167086712295261078746866572176930992947768289998049835450133740891917368690626067525635811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanH0) + ((q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G004082F04AtanUp - q11EdgeS004G004082F04AtanDown)) = N3.frac (1516150957790884165396601906378906230360410093377510294106305985276802167086712295261078746866572176930992947768289998049835450133740891917368690626067525635811) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G004082F04AtanSeries.lo = N3.frac (1516150957775205937122025744976834871653971555756885797854811117102062263607452047515675758368624569595100334277567458762053145424865064647330467915110214168861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfbede853b192e6e
  have hBridge52 : q11EdgeS004G004082F04AtanSeries.hi = N3.frac (1516150957790884165396601906378906230360410093377510294106305985276802167086712295261078746866572176930992947768289998049835450133740891917368690626067525635811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0c3d04c33c815c6
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1516150957775205937122025744976834871653971555756885797854811117102062263607452047515675758368624569595100334277567458762053145424865064647330467915110214168861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1516150957775205937122025744976834871653971555756885797854811117102062263607452047515675758368624569595100334277567458762053145424865064647330467915110214168861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanH0) - ((q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanP6) / (13 : Rat))) = q11EdgeS004G004082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1516150957790884165396601906378906230360410093377510294106305985276802167086712295261078746866572176930992947768289998049835450133740891917368690626067525635811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1516150957790884165396601906378906230360410093377510294106305985276802167086712295261078746866572176930992947768289998049835450133740891917368690626067525635811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanH0) + ((q11EdgeS004G004082F04AtanDown * q11EdgeS004G004082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G004082F04AtanUp - q11EdgeS004G004082F04AtanDown)) = q11EdgeS004G004082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2fb6d7b34dd6a433 : q11EdgeS004G004082F04AtanShifted.lo = N3.frac (1516150957775205937122025744976834871653971555756885797854811117102062263607452047515675758368624569595100334277567458762053145424865064647330467915110214168861) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b800b06bd6606d00 : q11EdgeS004G004082F04AtanShifted.hi = N3.frac (1516150957790884165396601906378906230360410093377510294106305985276802167086712295261078746866572176930992947768289998049835450133740891917368690626067525635811) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F04AtanShifted_exact : atanS q11EdgeS004G004082F04AtanReduced = q11EdgeS004G004082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G004082F04AtanReduced q11EdgeS004G004082F04AtanRatio q11EdgeS004G004082F04AtanIndex q11EdgeS004G004082F04AtanSeries q11EdgeS004G004082F04AtanShifted
    q11EdgeS004G004082F04AtanIndex_exact q11EdgeS004G004082F04AtanRatio_exact q11EdgeS004G004082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F04AtanSeries.lo = N3.frac (1516150957775205937122025744976834871653971555756885797854811117102062263607452047515675758368624569595100334277567458762053145424865064647330467915110214168861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfbede853b192e6e
  have hBridge5 : q11EdgeS004G004082F04AtanSeries.hi = N3.frac (1516150957790884165396601906378906230360410093377510294106305985276802167086712295261078746866572176930992947768289998049835450133740891917368690626067525635811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0c3d04c33c815c6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1516150957775205937122025744976834871653971555756885797854811117102062263607452047515675758368624569595100334277567458762053145424865064647330467915110214168861 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1516150957775205937122025744976834871653971555756885797854811117102062263607452047515675758368624569595100334277567458762053145424865064647330467915110214168861 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G004082F04AtanSeries.lo) = N3.frac (1516150957775205937122025744976834871653971555756885797854811117102062263607452047515675758368624569595100334277567458762053145424865064647330467915110214168861) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1516150957790884165396601906378906230360410093377510294106305985276802167086712295261078746866572176930992947768289998049835450133740891917368690626067525635811 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1516150957790884165396601906378906230360410093377510294106305985276802167086712295261078746866572176930992947768289998049835450133740891917368690626067525635811 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G004082F04AtanSeries.hi) = N3.frac (1516150957790884165396601906378906230360410093377510294106305985276802167086712295261078746866572176930992947768289998049835450133740891917368690626067525635811) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G004082F04AtanShifted.lo = N3.frac (1516150957775205937122025744976834871653971555756885797854811117102062263607452047515675758368624569595100334277567458762053145424865064647330467915110214168861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fb6d7b34dd6a433
  have hBridge17 : q11EdgeS004G004082F04AtanShifted.hi = N3.frac (1516150957790884165396601906378906230360410093377510294106305985276802167086712295261078746866572176930992947768289998049835450133740891917368690626067525635811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b800b06bd6606d00
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1516150957775205937122025744976834871653971555756885797854811117102062263607452047515675758368624569595100334277567458762053145424865064647330467915110214168861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1516150957775205937122025744976834871653971555756885797854811117102062263607452047515675758368624569595100334277567458762053145424865064647330467915110214168861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G004082F04AtanSeries.lo) = q11EdgeS004G004082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1516150957790884165396601906378906230360410093377510294106305985276802167086712295261078746866572176930992947768289998049835450133740891917368690626067525635811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1516150957790884165396601906378906230360410093377510294106305985276802167086712295261078746866572176930992947768289998049835450133740891917368690626067525635811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G004082F04AtanSeries.hi) = q11EdgeS004G004082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G004082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2e4339254bbaaf1c : q11EdgeS004G004082F04AtanPositive.lo = N3.frac (485778892734324100917951665161801919832205621046738615198518198950533215304233480121840386243087813488316005844668575034235818750795517793188464339421322517351975826540093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8b085825459438d : q11EdgeS004G004082F04AtanPositive.hi = N3.frac (485778892734623139392234348384085390229490120622718428371479980974302269953859419906433245465122473421178786243886161349523136499917407508501950659646156310470544867391545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G004082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G004082F04AtanPositive_exact : atanP q11EdgeS004G004082F04AtanMagnitude = q11EdgeS004G004082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G004082F04AtanMagnitude q11EdgeS004G004082F04AtanReduced q11EdgeS004G004082F04AtanShifted q11EdgeS004G004082F04AtanPositive
    q11EdgeS004G004082F04AtanReduced_exact q11EdgeS004G004082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F04AtanMagnitude = N3.frac (2264852837803696437749) (200405774737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt7 : (1 : Int) * 200405774737500000000 < (2264852837803696437749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2064447063066196437748 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G004082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G004082F04AtanShifted.lo = N3.frac (1516150957775205937122025744976834871653971555756885797854811117102062263607452047515675758368624569595100334277567458762053145424865064647330467915110214168861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fb6d7b34dd6a433
  have hBridge24 : q11EdgeS004G004082F04AtanShifted.hi = N3.frac (1516150957790884165396601906378906230360410093377510294106305985276802167086712295261078746866572176930992947768289998049835450133740891917368690626067525635811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b800b06bd6606d00
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1516150957790884165396601906378906230360410093377510294106305985276802167086712295261078746866572176930992947768289998049835450133740891917368690626067525635811 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (485778892734324100917951665161801919832205621046738615198518198950533215304233480121840386243087813488316005844668575034235818750795517793188464339421322517351975826540093673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082F04AtanShifted.hi) = N3.frac (485778892734324100917951665161801919832205621046738615198518198950533215304233480121840386243087813488316005844668575034235818750795517793188464339421322517351975826540093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1516150957775205937122025744976834871653971555756885797854811117102062263607452047515675758368624569595100334277567458762053145424865064647330467915110214168861 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (485778892734623139392234348384085390229490120622718428371479980974302269953859419906433245465122473421178786243886161349523136499917407508501950659646156310470544867391545111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082F04AtanShifted.lo) = N3.frac (485778892734623139392234348384085390229490120622718428371479980974302269953859419906433245465122473421178786243886161349523136499917407508501950659646156310470544867391545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G004082F04AtanPositive.lo = N3.frac (485778892734324100917951665161801919832205621046738615198518198950533215304233480121840386243087813488316005844668575034235818750795517793188464339421322517351975826540093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e4339254bbaaf1c
  have hBridge46 : q11EdgeS004G004082F04AtanPositive.hi = N3.frac (485778892734623139392234348384085390229490120622718428371479980974302269953859419906433245465122473421178786243886161349523136499917407508501950659646156310470544867391545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8b085825459438d
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (485778892734324100917951665161801919832205621046738615198518198950533215304233480121840386243087813488316005844668575034235818750795517793188464339421322517351975826540093673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (485778892734324100917951665161801919832205621046738615198518198950533215304233480121840386243087813488316005844668575034235818750795517793188464339421322517351975826540093673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G004082F04AtanShifted.hi) = q11EdgeS004G004082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (485778892734623139392234348384085390229490120622718428371479980974302269953859419906433245465122473421178786243886161349523136499917407508501950659646156310470544867391545111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (485778892734623139392234348384085390229490120622718428371479980974302269953859419906433245465122473421178786243886161349523136499917407508501950659646156310470544867391545111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G004082F04AtanShifted.lo) = q11EdgeS004G004082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G004082F04AtanValue_exact : atanI q11EdgeS004G004082F04AtanArgument = q11EdgeS004G004082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G004082F04AtanArgument q11EdgeS004G004082F04AtanMagnitude q11EdgeS004G004082F04AtanPositive q11EdgeS004G004082F04AtanValue
    q11EdgeS004G004082F04AtanMagnitude_exact q11EdgeS004G004082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F04AtanArgument = N3.frac (2264852837803696437749) (200405774737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200405774737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200405774737499999999 rfl
  have hInt7 : (0 : Int) * 200405774737500000000 ≤ (2264852837803696437749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2264852837803696437749 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G004082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G004082F04AtanPositive.lo = N3.frac (485778892734324100917951665161801919832205621046738615198518198950533215304233480121840386243087813488316005844668575034235818750795517793188464339421322517351975826540093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e4339254bbaaf1c
  have hBridge10 : q11EdgeS004G004082F04AtanPositive.hi = N3.frac (485778892734623139392234348384085390229490120622718428371479980974302269953859419906433245465122473421178786243886161349523136499917407508501950659646156310470544867391545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8b085825459438d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1630071137392 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (485778892734324100917951665161801919832205621046738615198518198950533215304233480121840386243087813488316005844668575034235818750795517793188464339421322517351975826540093673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 250008853919237072065556852527551723203279466820600694003314496084629713106303827272692673855150910898635002930734227723418148512387062209482582556059006968901416527748661248 rfl
  have hInt13 : (485778892734324100917951665161801919832205621046738615198518198950533215304233480121840386243087813488316005844668575034235818750795517793188464339421322517351975826540093673 : Int) * 1099511627776 < ((1630071137392 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 77657545931166729122763436124890951933606401988310091423962969861793279913804095671122662386672095232168754150434535384604498867856065635155603055637530631098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS004G004082F04AtanPositive.lo) = N3.frac (1630071137392) 1099511627776 := root129_rdn_cert (1630071137392 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1630071137394 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (485778892734623139392234348384085390229490120622718428371479980974302269953859419906433245465122473421178786243886161349523136499917407508501950659646156310470544867391545111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 251138733695037814579099936091698587025539769931266292568045830645125122157649352974219287085890457156786692176906156081340856649628512440759791115212742847319828135344603135 rfl
  have hInt17 : (485778892734623139392234348384085390229490120622718428371479980974302269953859419906433245465122473421178786243886161349523136499917407508501950659646156310470544867391545111 : Int) * 1099511627776 ≤ (1630071137394 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 76527666155365986609220352560744088111346098877644492859231635301297870862458569969596049155932548974017064904262607026681790730614615403878394496483794752680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS004G004082F04AtanPositive.hi) = N3.frac (1630071137394) 1099511627776 := root129_rup_cert (1630071137394 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G004082F04AtanValue.lo = N3.frac (101879446087) (68719476736) := rfl
  have hBridge20 : q11EdgeS004G004082F04AtanValue.hi = N3.frac (815035568697) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1630071137392 : Int) * 68719476736 = (101879446087 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G004082F04AtanPositive.lo) = q11EdgeS004G004082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1630071137394 : Int) * 549755813888 = (815035568697 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G004082F04AtanPositive.hi) = q11EdgeS004G004082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G004082F04 : EV := ⟨⟨((7686606999629 : Rat) / 1099511627776), ((7686607001009 : Rat) / 1099511627776)⟩, ⟨((2099032966851 : Rat) / 1099511627776), ((131189560441 : Rat) / 68719476736)⟩, ⟨((101879446087 : Rat) / 68719476736), ((815035568697 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G004082F04AtU_exact : edge q11EdgeS004G004082F04U q11EdgeS004G004082Y = q11EdgeS004G004082F04 := by
  refine q11Edge082_exact q11EdgeS004G004082F04U q11EdgeS004G004082Y q11EdgeS004G004082F04LogArgument q11EdgeS004G004082F04AtanArgument q11EdgeS004G004082F04LogValue q11EdgeS004G004082F04AtanValue q11EdgeS004G004082F04
    q11EdgeS004G004082F04LogArgument_exact q11EdgeS004G004082F04AtanArgument_exact q11EdgeS004G004082F04LogValue_exact q11EdgeS004G004082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G004082F04U = N3.frac (2264852837803696437749) (337007526277920005000) := rfl
  have hBridge5 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := rfl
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
  have hInt17 : 0 < (337007526277920005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337007526277920004999 rfl
  have hInt18 : (0 : Int) * 337007526277920005000 ≤ (2264852837803696437749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2264852837803696437749 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G004082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (67401505255584001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67401505255584000 rfl
  have hInt22 : (0 : Int) * 67401505255584001 ≤ (40081154947500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40081154947500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G004082F04LogValue.lo = N3.frac (2099032966851) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G004082F04LogValue.hi = N3.frac (131189560441) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2099032966851 : Int) * (1099511627776 : Int) = (2099032966851 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F04LogValue.lo) = N3.frac (2099032966851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (131189560441 : Int) * (68719476736 : Int) = (131189560441 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F04LogValue.hi) = N3.frac (131189560441) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G004082F04AtanValue.lo = N3.frac (101879446087) (68719476736) := rfl
  have hBridge37 : q11EdgeS004G004082F04AtanValue.hi = N3.frac (815035568697) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2099032966851 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (999521339075 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F04LogValue.lo) - (1 : Rat)) = N3.frac (999521339075) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (14821747751623956770602562355200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2264852837803696437749 : Int) * (999521339075 : Int) * (14821747751623956770602562355200 : Int) = (90550749649974577817747514349687 : Int) * 337007526277920005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F04LogValue.lo) - (1 : Rat))) = N3.frac (90550749649974577817747514349687) (14821747751623956770602562355200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1433105251355967354830848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40081154947500000 : Int) * (101879446087 : Int) * (1433105251355967354830848 : Int) = (1263442408594838974453125 : Int) * 67401505255584001 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS004G004082Y * q11EdgeS004G004082F04AtanValue.lo) = N3.frac (1263442408594838974453125) (1433105251355967354830848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14821747751623956770602562355200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1433105251355967354830848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (14821747751623956770602562355200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((90550749649974577817747514349687 : Int) * 1433105251355967354830848 + (1263442408594838974453125 : Int) * 14821747751623956770602562355200) * (14821747751623956770602562355200 : Int) = (103617776416625840427131514349687 : Int) * 14821747751623956770602562355200 * 1433105251355967354830848 := rfl
  have hBridge57 : ((q11EdgeS004G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F04AtanValue.lo)) = N3.frac (103617776416625840427131514349687) (14821747751623956770602562355200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((131189560441 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (62470083705 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F04LogValue.hi) - (1 : Rat)) = N3.frac (62470083705) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (337007526277920005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4631796172382486490813300736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2264852837803696437749 : Int) * (62470083705 : Int) * (4631796172382486490813300736000 : Int) = (28297109271420740964918070356009 : Int) * 337007526277920005000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS004G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F04LogValue.hi) - (1 : Rat))) = N3.frac (28297109271420740964918070356009) (4631796172382486490813300736000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67401505255584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40081154947500000 : Int) * (815035568697 : Int) * (1157949043095621622703325184 : Int) = (1020861466145882427450234375 : Int) * 67401505255584001 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G004082Y * q11EdgeS004G004082F04AtanValue.hi) = N3.frac (1020861466145882427450234375) (1157949043095621622703325184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4631796172382486490813300736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1157949043095621622703325184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4631796172382486490813300736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((28297109271420740964918070356009 : Int) * 1157949043095621622703325184 + (1020861466145882427450234375 : Int) * 4631796172382486490813300736000) * (4631796172382486490813300736000 : Int) = (32380555136004270674719007856009 : Int) * 4631796172382486490813300736000 * 1157949043095621622703325184 := rfl
  have hBridge77 : ((q11EdgeS004G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F04AtanValue.hi)) = N3.frac (32380555136004270674719007856009) (4631796172382486490813300736000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14821747751623956770602562355200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7686606999629 : Int) * 14821747751623956770602562355200 ≤ (103617776416625840427131514349687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5803092820836401528999679885312 rfl
  have hInt80 : (103617776416625840427131514349687 : Int) * 1099511627776 < ((7686606999629 : Int)+1) * 14821747751623956770602562355200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9018654930787555241602882469887 rfl
  have hBridge81 : (rdn ((q11EdgeS004G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F04AtanValue.lo))) = N3.frac (7686606999629) 1099511627776 := root129_rdn_cert (7686606999629 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4631796172382486490813300736000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7686607001009 : Int)-1) * 4631796172382486490813300736000 < (32380555136004270674719007856009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1294834595498625985628271017983 rfl
  have hInt84 : (32380555136004270674719007856009 : Int) * 1099511627776 ≤ (7686607001009 : Int) * 4631796172382486490813300736000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3336961576883860505185029718016 rfl
  have hBridge85 : (rup ((q11EdgeS004G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F04AtanValue.hi))) = N3.frac (7686607001009) 1099511627776 := root129_rup_cert (7686607001009 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G004082F04.g.lo = N3.frac (7686606999629) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7686606999629 : Int) * 1099511627776 = (7686606999629 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F04AtanValue.lo))) = q11EdgeS004G004082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G004082F04.g.hi = N3.frac (7686607001009) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7686607001009 : Int) * 1099511627776 = (7686607001009 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G004082Y * q11EdgeS004G004082F04AtanValue.hi))) = q11EdgeS004G004082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G004082F04.l.lo = N3.frac (2099032966851) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2099032966851 : Int) * 1099511627776 = (2099032966851 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F04LogValue.lo) = q11EdgeS004G004082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G004082F04.l.hi = N3.frac (131189560441) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (131189560441 : Int) * 68719476736 = (131189560441 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G004082F04LogValue.hi) = q11EdgeS004G004082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G004082F04.a.lo = N3.frac (101879446087) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (101879446087 : Int) * 68719476736 = (101879446087 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS004G004082F04AtanValue.lo = q11EdgeS004G004082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G004082F04.a.hi = N3.frac (815035568697) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (815035568697 : Int) * 549755813888 = (815035568697 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G004082F04AtanValue.hi = q11EdgeS004G004082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G004082F04_exact : edge (q11EdgeS004G004082X + frequencyEdge 4) q11EdgeS004G004082Y = q11EdgeS004G004082F04 := by
  rw [q11EdgeS004G004082F04U_exact]
  exact q11EdgeS004G004082F04AtU_exact

end Li2Lean.P0.Q11Data
end
