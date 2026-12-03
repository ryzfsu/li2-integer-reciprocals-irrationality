/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G032.Coordinates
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
def q11EdgeS003G032082P04U : Rat := ((2024538156601403364931 : Rat) / 1301057368805372845000)
def q11EdgeS003G032082P04LogArgument : Rat := ((4433442182225328125841514621822329560634761 : Rat) / 1692750276922759972597369339463394025000000)
def q11EdgeS003G032082P04AtanArgument : Rat := ((2024538156601403364931 : Rat) / 578521766825000000000)
theorem q11EdgeS003G032082P04U_exact : q11EdgeS003G032082X - pinnedEdge 4 = q11EdgeS003G032082P04U := by
  have hBridge1 : q11EdgeS003G032082X = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000331183205432998681 : Int) * 32 - (24 : Int) * 1301057368805372845000) * (1301057368805372845000 : Int) = (2024538156601403364931 : Int) * 1301057368805372845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G032082X - pinnedEdge 4) = N3.frac (2024538156601403364931) (1301057368805372845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G032082P04U = N3.frac (2024538156601403364931) (1301057368805372845000) := rfl
  have hInt9 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2024538156601403364931 : Int) * 1301057368805372845000 = (2024538156601403364931 : Int) * 1301057368805372845000 := rfl
  have hBridge12 : (q11EdgeS003G032082X - pinnedEdge 4) = q11EdgeS003G032082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G032082P04LogArgument_exact : q11EdgeS003G032082P04U ^ 2 + q11EdgeS003G032082Y ^ 2 = q11EdgeS003G032082P04LogArgument := by
  have hBridge1 : q11EdgeS003G032082P04U = N3.frac (2024538156601403364931) (1301057368805372845000) := rfl
  have hInt2 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2024538156601403364931 : Int) * (2024538156601403364931 : Int) * (1692750276922759972597369339463394025000000 : Int) = (4098754747535008455260889621822329560634761 : Int) * 1301057368805372845000 * 1301057368805372845000 := rfl
  have hBridge6 : (q11EdgeS003G032082P04U * q11EdgeS003G032082P04U) = N3.frac (4098754747535008455260889621822329560634761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P04U ^ 2) = (q11EdgeS003G032082P04U * q11EdgeS003G032082P04U) := pow_two q11EdgeS003G032082P04U
  have hBridge8 : (q11EdgeS003G032082P04U ^ 2) = N3.frac (4098754747535008455260889621822329560634761) (1692750276922759972597369339463394025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt10 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67710011076910398903894773578535761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (115704353365000000 : Int) * (115704353365000000 : Int) * (67710011076910398903894773578535761 : Int) = (13387497387612786823225000000000000 : Int) * 260211473761074569 * 260211473761074569 := rfl
  have hBridge14 : (q11EdgeS003G032082Y * q11EdgeS003G032082Y) = N3.frac (13387497387612786823225000000000000) (67710011076910398903894773578535761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G032082Y ^ 2) = (q11EdgeS003G032082Y * q11EdgeS003G032082Y) := pow_two q11EdgeS003G032082Y
  have hBridge16 : (q11EdgeS003G032082Y ^ 2) = N3.frac (13387497387612786823225000000000000) (67710011076910398903894773578535761) := hBridge15.trans hBridge14
  have hInt17 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67710011076910398903894773578535761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4098754747535008455260889621822329560634761 : Int) * 67710011076910398903894773578535761 + (13387497387612786823225000000000000 : Int) * 1692750276922759972597369339463394025000000) * (1692750276922759972597369339463394025000000 : Int) = (4433442182225328125841514621822329560634761 : Int) * 1692750276922759972597369339463394025000000 * 67710011076910398903894773578535761 := rfl
  have hBridge21 : ((q11EdgeS003G032082P04U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = N3.frac (4433442182225328125841514621822329560634761) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G032082P04LogArgument = N3.frac (4433442182225328125841514621822329560634761) (1692750276922759972597369339463394025000000) := rfl
  have hInt23 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4433442182225328125841514621822329560634761 : Int) * 1692750276922759972597369339463394025000000 = (4433442182225328125841514621822329560634761 : Int) * 1692750276922759972597369339463394025000000 := rfl
  have hBridge26 : ((q11EdgeS003G032082P04U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = q11EdgeS003G032082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G032082P04AtanArgument_exact : q11EdgeS003G032082P04U / q11EdgeS003G032082Y = q11EdgeS003G032082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G032082P04U = N3.frac (2024538156601403364931) (1301057368805372845000) := rfl
  have hBridge2 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (115704353365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2024538156601403364931 : Int) * 260211473761074569 * (578521766825000000000 : Int) = (2024538156601403364931 : Int) * 1301057368805372845000 * (115704353365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G032082P04U / q11EdgeS003G032082Y) = N3.frac (2024538156601403364931) (578521766825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G032082P04AtanArgument = N3.frac (2024538156601403364931) (578521766825000000000) := rfl
  have hInt10 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2024538156601403364931 : Int) * 578521766825000000000 = (2024538156601403364931 : Int) * 578521766825000000000 := rfl
  have hBridge13 : (q11EdgeS003G032082P04U / q11EdgeS003G032082Y) = q11EdgeS003G032082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G032082P04LogK : Int := 1
def q11EdgeS003G032082P04LogDown : Rat := ((719926219609 : Rat) / 549755813888)
def q11EdgeS003G032082P04LogUp : Rat := ((1439852439219 : Rat) / 1099511627776)
def q11EdgeS003G032082P04LogY : Rat := ((170170405721 : Rat) / 1269682033497)
theorem q11EdgeS003G032082P04LogK_exact : logRed q11EdgeS003G032082P04LogArgument = q11EdgeS003G032082P04LogK := by
  have hBridge1 : q11EdgeS003G032082P04LogArgument = N3.frac (4433442182225328125841514621822329560634761) (1692750276922759972597369339463394025000000) := rfl
  have hInt2 : (1692750276922759972597369339463394025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (686288968429020434622404099008833381606841 : Int) * 4433442182225328125841514621822329560634761 + (-1797443192483353075403952968961962316293044 : Int) * 1692750276922759972597369339463394025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G032082P04LogArgument.num = (4433442182225328125841514621822329560634761 : Int) ∧ q11EdgeS003G032082P04LogArgument.den = (1692750276922759972597369339463394025000000 : Nat) := N3.canonical hInt2 (686288968429020434622404099008833381606841) (-1797443192483353075403952968961962316293044) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4433442182225328125841514621822329560634761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4433442182225328125841514621822329560634761 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4433442182225328125841514621822329560634761 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1692750276922759972597369339463394025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1692750276922759972597369339463394025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1692750276922759972597369339463394025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3385500553845519945194738678926788050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4433442182225328125841514621822329560634761 : Int) * 1 * (3385500553845519945194738678926788050000000 : Int) = (4433442182225328125841514621822329560634761 : Int) * 1692750276922759972597369339463394025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G032082P04LogArgument / pow2z (1 : Int)) = N3.frac (4433442182225328125841514621822329560634761) (3385500553845519945194738678926788050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3385500553845519945194738678926788050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3385500553845519945194738678926788049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (4433442182225328125841514621822329560634761 : Int) * 3 ≤ (4 : Int) * 3385500553845519945194738678926788050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 241675668706095403254410850240163518095717 rfl
  have hBridge42 : (q11EdgeS003G032082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3385500553845519945194738678926788050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3385500553845519945194738678926788049999999 rfl
  have hInt45 : (2 : Int) * 3385500553845519945194738678926788050000000 ≤ (4433442182225328125841514621822329560634761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6529325438984944487135066507613412581904283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G032082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G032082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G032082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4433442182225328125841514621822329560634761 : Int) - (Nat.log2 1692750276922759972597369339463394025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G032082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G032082P04LogDown_exact : rdn (q11EdgeS003G032082P04LogArgument / pow2z q11EdgeS003G032082P04LogK) = q11EdgeS003G032082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G032082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G032082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P04LogArgument = N3.frac (4433442182225328125841514621822329560634761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3385500553845519945194738678926788050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4433442182225328125841514621822329560634761 : Int) * 1 * (3385500553845519945194738678926788050000000 : Int) = (4433442182225328125841514621822329560634761 : Int) * 1692750276922759972597369339463394025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P04LogArgument / pow2z q11EdgeS003G032082P04LogK) = N3.frac (4433442182225328125841514621822329560634761) (3385500553845519945194738678926788050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3385500553845519945194738678926788050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1439852439218 : Int) * 3385500553845519945194738678926788050000000 ≤ (4433442182225328125841514621822329560634761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 990298609604946764347918443255214018721536 rfl
  have hInt18 : (4433442182225328125841514621822329560634761 : Int) * 1099511627776 < ((1439852439218 : Int)+1) * 3385500553845519945194738678926788050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2395201944240573180846820235671574031278463 rfl
  have hBridge19 : (rdn (q11EdgeS003G032082P04LogArgument / pow2z q11EdgeS003G032082P04LogK)) = N3.frac (1439852439218) 1099511627776 := root129_rdn_cert (1439852439218 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082P04LogDown = N3.frac (719926219609) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1439852439218 : Int) * 549755813888 = (719926219609 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G032082P04LogArgument / pow2z q11EdgeS003G032082P04LogK)) = q11EdgeS003G032082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082P04LogUp_exact : rup (q11EdgeS003G032082P04LogArgument / pow2z q11EdgeS003G032082P04LogK) = q11EdgeS003G032082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G032082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G032082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P04LogArgument = N3.frac (4433442182225328125841514621822329560634761) (1692750276922759972597369339463394025000000) := rfl
  have hInt10 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3385500553845519945194738678926788050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4433442182225328125841514621822329560634761 : Int) * 1 * (3385500553845519945194738678926788050000000 : Int) = (4433442182225328125841514621822329560634761 : Int) * 1692750276922759972597369339463394025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P04LogArgument / pow2z q11EdgeS003G032082P04LogK) = N3.frac (4433442182225328125841514621822329560634761) (3385500553845519945194738678926788050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3385500553845519945194738678926788050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1439852439219 : Int)-1) * 3385500553845519945194738678926788050000000 < (4433442182225328125841514621822329560634761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990298609604946764347918443255214018721535 rfl
  have hInt18 : (4433442182225328125841514621822329560634761 : Int) * 1099511627776 ≤ (1439852439219 : Int) * 3385500553845519945194738678926788050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2395201944240573180846820235671574031278464 rfl
  have hBridge19 : (rup (q11EdgeS003G032082P04LogArgument / pow2z q11EdgeS003G032082P04LogK)) = N3.frac (1439852439219) 1099511627776 := root129_rup_cert (1439852439219 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082P04LogUp = N3.frac (1439852439219) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1439852439219 : Int) * 1099511627776 = (1439852439219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G032082P04LogArgument / pow2z q11EdgeS003G032082P04LogK)) = q11EdgeS003G032082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082P04LogY_exact : logCoordinate q11EdgeS003G032082P04LogDown = q11EdgeS003G032082P04LogY := by
  have hBridge1 : q11EdgeS003G032082P04LogDown = N3.frac (719926219609) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((719926219609 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (170170405721 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G032082P04LogDown - (1 : Rat)) = N3.frac (170170405721) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((719926219609 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1269682033497 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G032082P04LogDown + (1 : Rat)) = N3.frac (1269682033497) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170170405721 : Int) * 549755813888 * (1269682033497 : Int) = (170170405721 : Int) * 549755813888 * (1269682033497 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G032082P04LogDown - (1 : Rat)) / (q11EdgeS003G032082P04LogDown + (1 : Rat))) = N3.frac (170170405721) (1269682033497) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G032082P04LogDown = ((q11EdgeS003G032082P04LogDown - (1 : Rat)) / (q11EdgeS003G032082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G032082P04LogDown = N3.frac (170170405721) (1269682033497) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G032082P04LogY = N3.frac (170170405721) (1269682033497) := rfl
  have hInt23 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170170405721 : Int) * 1269682033497 = (170170405721 : Int) * 1269682033497 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G032082P04LogDown = q11EdgeS003G032082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G032082P04LogH0 : Rat := ((1405756466701354979134353766356490429405074309763256968401415451980764821707679199037755749297741544874057664429434790852036 : Rat) / 1397298576871623264871123531462559413218088373932683410760961270437158864425706995031206835338959537411802343621386096352955)
def q11EdgeS003G032082P04LogH1 : Rat := ((292074710722062734024941050692770593591213634525417938849608281156532193886656036574421608428831641 : Rat) / 866760813154997864625919364807290716420119293356486034827614210453533277841337891422197115307621995)
def q11EdgeS003G032082P04LogH2 : Rat := ((108931668864095738738863122065580497804904826842429773598305507334569608736 : Rat) / 537661971218150326510221619468705032143684577403599499896565527556543158555)
def q11EdgeS003G032082P04LogH3 : Rat := ((9664177193620397313972337203493456471454595858205 : Rat) / 66703614401287549007824541690526511028442841640079)
def q11EdgeS003G032082P04LogH4 : Rat := ((666431067810559076900284 : Rat) / 5911005709345282443513033)
def q11EdgeS003G032082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082P04LogP1 : Rat := ((28957966983249749529841 : Rat) / 1612092466185077030049009)
def q11EdgeS003G032082P04LogP2 : Rat := ((838563851802982599567373277307061800549485281 : Rat) / 2598842119530683727577579546384149780328941882081)
def q11EdgeS003G032082P04LogP3 : Rat := ((24283104333857506066924958352697854219063312024118842087384299770321 : Rat) / 4189573801699872674105623008847052198522217486261814284908302812128907729)
def q11EdgeS003G032082P04LogP4 : Rat := ((703189333550654563603195993954177844879797433726200949232101316445163553216665674035648961 : Rat) / 6753980362246736607474696349147719868208721766414176894760630211326233333828606946146990508890561)
def q11EdgeS003G032082P04LogP5 : Rat := ((20362933503933250216303105210620648877314300284827885788118886169123686317849824792947974212912341352083070145201 : Rat) / 10888040858739921544450313232175787635465623692981948655280217691718121021499015545697715600043840551260797482764047504049)
def q11EdgeS003G032082P04LogP6 : Rat := ((589669156089009193468373804975296723206804389698709003476963296225407800000095308175382006722333974878895372822032822913322773352443041 : Rat) / 17552528639889924040427280289256557805302846972125699977597335711959802324218060612329183370505552356312699645979145572061683921495085098595937441)
theorem q11EdgeS003G032082P04LogH6_exact : hsum (q11EdgeS003G032082P04LogY ^ 2) 6 0 = q11EdgeS003G032082P04LogH6 := by
  have hBridge1 : q11EdgeS003G032082P04LogY = N3.frac (170170405721) (1269682033497) := rfl
  have hInt2 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170170405721 : Int) * (170170405721 : Int) * (1612092466185077030049009 : Int) = (28957966983249749529841 : Int) * 1269682033497 * 1269682033497 := rfl
  have hBridge6 : (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) = N3.frac (28957966983249749529841) (1612092466185077030049009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P04LogY ^ 2) = (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) := pow_two q11EdgeS003G032082P04LogY
  have hBridge8 : (q11EdgeS003G032082P04LogY ^ 2) = N3.frac (28957966983249749529841) (1612092466185077030049009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G032082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G032082P04LogH5_exact : hsum (q11EdgeS003G032082P04LogY ^ 2) 5 1 = q11EdgeS003G032082P04LogH5 := by
  have hBridge1 : q11EdgeS003G032082P04LogY = N3.frac (170170405721) (1269682033497) := rfl
  have hInt2 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170170405721 : Int) * (170170405721 : Int) * (1612092466185077030049009 : Int) = (28957966983249749529841 : Int) * 1269682033497 * 1269682033497 := rfl
  have hBridge6 : (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) = N3.frac (28957966983249749529841) (1612092466185077030049009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P04LogY ^ 2) = (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) := pow_two q11EdgeS003G032082P04LogY
  have hBridge8 : (q11EdgeS003G032082P04LogY ^ 2) = N3.frac (28957966983249749529841) (1612092466185077030049009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28957966983249749529841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1612092466185077030049009 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G032082P04LogY ^ 2) * q11EdgeS003G032082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082P04LogY ^ 2) * q11EdgeS003G032082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082P04LogY ^ 2) * q11EdgeS003G032082P04LogH6)) = q11EdgeS003G032082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P04LogY ^ 2) 5 0 q11EdgeS003G032082P04LogH6 q11EdgeS003G032082P04LogH5 q11EdgeS003G032082P04LogH6_exact hBridge32
theorem q11EdgeS003G032082P04LogH4_exact : hsum (q11EdgeS003G032082P04LogY ^ 2) 4 2 = q11EdgeS003G032082P04LogH4 := by
  have hBridge1 : q11EdgeS003G032082P04LogY = N3.frac (170170405721) (1269682033497) := rfl
  have hInt2 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170170405721 : Int) * (170170405721 : Int) * (1612092466185077030049009 : Int) = (28957966983249749529841 : Int) * 1269682033497 * 1269682033497 := rfl
  have hBridge6 : (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) = N3.frac (28957966983249749529841) (1612092466185077030049009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P04LogY ^ 2) = (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) := pow_two q11EdgeS003G032082P04LogY
  have hBridge8 : (q11EdgeS003G032082P04LogY ^ 2) = N3.frac (28957966983249749529841) (1612092466185077030049009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P04LogH4 = N3.frac (666431067810559076900284) (5911005709345282443513033) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17733017128035847330539099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28957966983249749529841 : Int) * (1 : Int) * (17733017128035847330539099 : Int) = (28957966983249749529841 : Int) * 1612092466185077030049009 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G032082P04LogY ^ 2) * q11EdgeS003G032082P04LogH5) = N3.frac (28957966983249749529841) (17733017128035847330539099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17733017128035847330539099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5911005709345282443513033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17733017128035847330539099 + (28957966983249749529841 : Int) * 9) * (5911005709345282443513033 : Int) = (666431067810559076900284 : Int) * 9 * 17733017128035847330539099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082P04LogY ^ 2) * q11EdgeS003G032082P04LogH5)) = N3.frac (666431067810559076900284) (5911005709345282443513033) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5911005709345282443513033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5911005709345282443513033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (666431067810559076900284 : Int) * 5911005709345282443513033 = (666431067810559076900284 : Int) * 5911005709345282443513033 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082P04LogY ^ 2) * q11EdgeS003G032082P04LogH5)) = q11EdgeS003G032082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P04LogY ^ 2) 4 1 q11EdgeS003G032082P04LogH5 q11EdgeS003G032082P04LogH4 q11EdgeS003G032082P04LogH5_exact hBridge32
theorem q11EdgeS003G032082P04LogH3_exact : hsum (q11EdgeS003G032082P04LogY ^ 2) 3 3 = q11EdgeS003G032082P04LogH3 := by
  have hBridge1 : q11EdgeS003G032082P04LogY = N3.frac (170170405721) (1269682033497) := rfl
  have hInt2 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170170405721 : Int) * (170170405721 : Int) * (1612092466185077030049009 : Int) = (28957966983249749529841 : Int) * 1269682033497 * 1269682033497 := rfl
  have hBridge6 : (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) = N3.frac (28957966983249749529841) (1612092466185077030049009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P04LogY ^ 2) = (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) := pow_two q11EdgeS003G032082P04LogY
  have hBridge8 : (q11EdgeS003G032082P04LogY ^ 2) = N3.frac (28957966983249749529841) (1612092466185077030049009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P04LogH3 = N3.frac (9664177193620397313972337203493456471454595858205) (66703614401287549007824541690526511028442841640079) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P04LogH4 = N3.frac (666431067810559076900284) (5911005709345282443513033) := rfl
  have hInt19 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5911005709345282443513033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9529087771612507001117791670075215861206120234297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28957966983249749529841 : Int) * (666431067810559076900284 : Int) * (9529087771612507001117791670075215861206120234297 : Int) = (19298488858270044693506504774034372892639374844 : Int) * 1612092466185077030049009 * 5911005709345282443513033 := rfl
  have hBridge23 : ((q11EdgeS003G032082P04LogY ^ 2) * q11EdgeS003G032082P04LogH4) = N3.frac (19298488858270044693506504774034372892639374844) (9529087771612507001117791670075215861206120234297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9529087771612507001117791670075215861206120234297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66703614401287549007824541690526511028442841640079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9529087771612507001117791670075215861206120234297 + (19298488858270044693506504774034372892639374844 : Int) * 7) * (66703614401287549007824541690526511028442841640079 : Int) = (9664177193620397313972337203493456471454595858205 : Int) * 7 * 9529087771612507001117791670075215861206120234297 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082P04LogY ^ 2) * q11EdgeS003G032082P04LogH4)) = N3.frac (9664177193620397313972337203493456471454595858205) (66703614401287549007824541690526511028442841640079) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66703614401287549007824541690526511028442841640079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66703614401287549007824541690526511028442841640079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9664177193620397313972337203493456471454595858205 : Int) * 66703614401287549007824541690526511028442841640079 = (9664177193620397313972337203493456471454595858205 : Int) * 66703614401287549007824541690526511028442841640079 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082P04LogY ^ 2) * q11EdgeS003G032082P04LogH4)) = q11EdgeS003G032082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P04LogY ^ 2) 3 2 q11EdgeS003G032082P04LogH4 q11EdgeS003G032082P04LogH3 q11EdgeS003G032082P04LogH4_exact hBridge32
theorem q11EdgeS003G032082P04LogH2_exact : hsum (q11EdgeS003G032082P04LogY ^ 2) 2 4 = q11EdgeS003G032082P04LogH2 := by
  have hBridge1 : q11EdgeS003G032082P04LogY = N3.frac (170170405721) (1269682033497) := rfl
  have hInt2 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170170405721 : Int) * (170170405721 : Int) * (1612092466185077030049009 : Int) = (28957966983249749529841 : Int) * 1269682033497 * 1269682033497 := rfl
  have hBridge6 : (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) = N3.frac (28957966983249749529841) (1612092466185077030049009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P04LogY ^ 2) = (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) := pow_two q11EdgeS003G032082P04LogY
  have hBridge8 : (q11EdgeS003G032082P04LogY ^ 2) = N3.frac (28957966983249749529841) (1612092466185077030049009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P04LogH2 = N3.frac (108931668864095738738863122065580497804904826842429773598305507334569608736) (537661971218150326510221619468705032143684577403599499896565527556543158555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P04LogH3 = N3.frac (9664177193620397313972337203493456471454595858205) (66703614401287549007824541690526511028442841640079) := rfl
  have hInt19 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66703614401287549007824541690526511028442841640079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (107532394243630065302044323893741006428736915480719899979313105511308631711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28957966983249749529841 : Int) * (9664177193620397313972337203493456471454595858205 : Int) * (107532394243630065302044323893741006428736915480719899979313105511308631711 : Int) = (279854924093134687363759634367898275233582272341974723798480364652195405 : Int) * 1612092466185077030049009 * 66703614401287549007824541690526511028442841640079 := rfl
  have hBridge23 : ((q11EdgeS003G032082P04LogY ^ 2) * q11EdgeS003G032082P04LogH3) = N3.frac (279854924093134687363759634367898275233582272341974723798480364652195405) (107532394243630065302044323893741006428736915480719899979313105511308631711) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (107532394243630065302044323893741006428736915480719899979313105511308631711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (537661971218150326510221619468705032143684577403599499896565527556543158555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 107532394243630065302044323893741006428736915480719899979313105511308631711 + (279854924093134687363759634367898275233582272341974723798480364652195405 : Int) * 5) * (537661971218150326510221619468705032143684577403599499896565527556543158555 : Int) = (108931668864095738738863122065580497804904826842429773598305507334569608736 : Int) * 5 * 107532394243630065302044323893741006428736915480719899979313105511308631711 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082P04LogY ^ 2) * q11EdgeS003G032082P04LogH3)) = N3.frac (108931668864095738738863122065580497804904826842429773598305507334569608736) (537661971218150326510221619468705032143684577403599499896565527556543158555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (537661971218150326510221619468705032143684577403599499896565527556543158555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (537661971218150326510221619468705032143684577403599499896565527556543158555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108931668864095738738863122065580497804904826842429773598305507334569608736 : Int) * 537661971218150326510221619468705032143684577403599499896565527556543158555 = (108931668864095738738863122065580497804904826842429773598305507334569608736 : Int) * 537661971218150326510221619468705032143684577403599499896565527556543158555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082P04LogY ^ 2) * q11EdgeS003G032082P04LogH3)) = q11EdgeS003G032082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P04LogY ^ 2) 2 3 q11EdgeS003G032082P04LogH3 q11EdgeS003G032082P04LogH2 q11EdgeS003G032082P04LogH3_exact hBridge32
theorem q11EdgeS003G032082P04LogH1_exact : hsum (q11EdgeS003G032082P04LogY ^ 2) 1 5 = q11EdgeS003G032082P04LogH1 := by
  have hBridge1 : q11EdgeS003G032082P04LogY = N3.frac (170170405721) (1269682033497) := rfl
  have hInt2 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170170405721 : Int) * (170170405721 : Int) * (1612092466185077030049009 : Int) = (28957966983249749529841 : Int) * 1269682033497 * 1269682033497 := rfl
  have hBridge6 : (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) = N3.frac (28957966983249749529841) (1612092466185077030049009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P04LogY ^ 2) = (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) := pow_two q11EdgeS003G032082P04LogY
  have hBridge8 : (q11EdgeS003G032082P04LogY ^ 2) = N3.frac (28957966983249749529841) (1612092466185077030049009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P04LogH1 = N3.frac (292074710722062734024941050692770593591213634525417938849608281156532193886656036574421608428831641) (866760813154997864625919364807290716420119293356486034827614210453533277841337891422197115307621995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P04LogH2 = N3.frac (108931668864095738738863122065580497804904826842429773598305507334569608736) (537661971218150326510221619468705032143684577403599499896565527556543158555) := rfl
  have hInt19 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (537661971218150326510221619468705032143684577403599499896565527556543158555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (866760813154997864625919364807290716420119293356486034827614210453533277841337891422197115307621995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28957966983249749529841 : Int) * (108931668864095738738863122065580497804904826842429773598305507334569608736 : Int) * (866760813154997864625919364807290716420119293356486034827614210453533277841337891422197115307621995 : Int) = (3154439670396779149634595757007021451173870073255927240403544338687767939543406100355903326290976 : Int) * 1612092466185077030049009 * 537661971218150326510221619468705032143684577403599499896565527556543158555 := rfl
  have hBridge23 : ((q11EdgeS003G032082P04LogY ^ 2) * q11EdgeS003G032082P04LogH2) = N3.frac (3154439670396779149634595757007021451173870073255927240403544338687767939543406100355903326290976) (866760813154997864625919364807290716420119293356486034827614210453533277841337891422197115307621995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (866760813154997864625919364807290716420119293356486034827614210453533277841337891422197115307621995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (866760813154997864625919364807290716420119293356486034827614210453533277841337891422197115307621995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 866760813154997864625919364807290716420119293356486034827614210453533277841337891422197115307621995 + (3154439670396779149634595757007021451173870073255927240403544338687767939543406100355903326290976 : Int) * 3) * (866760813154997864625919364807290716420119293356486034827614210453533277841337891422197115307621995 : Int) = (292074710722062734024941050692770593591213634525417938849608281156532193886656036574421608428831641 : Int) * 3 * 866760813154997864625919364807290716420119293356486034827614210453533277841337891422197115307621995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082P04LogY ^ 2) * q11EdgeS003G032082P04LogH2)) = N3.frac (292074710722062734024941050692770593591213634525417938849608281156532193886656036574421608428831641) (866760813154997864625919364807290716420119293356486034827614210453533277841337891422197115307621995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (866760813154997864625919364807290716420119293356486034827614210453533277841337891422197115307621995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (866760813154997864625919364807290716420119293356486034827614210453533277841337891422197115307621995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (292074710722062734024941050692770593591213634525417938849608281156532193886656036574421608428831641 : Int) * 866760813154997864625919364807290716420119293356486034827614210453533277841337891422197115307621995 = (292074710722062734024941050692770593591213634525417938849608281156532193886656036574421608428831641 : Int) * 866760813154997864625919364807290716420119293356486034827614210453533277841337891422197115307621995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082P04LogY ^ 2) * q11EdgeS003G032082P04LogH2)) = q11EdgeS003G032082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P04LogY ^ 2) 1 4 q11EdgeS003G032082P04LogH2 q11EdgeS003G032082P04LogH1 q11EdgeS003G032082P04LogH2_exact hBridge32
theorem q11EdgeS003G032082P04LogH0_exact : hsum (q11EdgeS003G032082P04LogY ^ 2) 0 6 = q11EdgeS003G032082P04LogH0 := by
  have hBridge1 : q11EdgeS003G032082P04LogY = N3.frac (170170405721) (1269682033497) := rfl
  have hInt2 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170170405721 : Int) * (170170405721 : Int) * (1612092466185077030049009 : Int) = (28957966983249749529841 : Int) * 1269682033497 * 1269682033497 := rfl
  have hBridge6 : (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) = N3.frac (28957966983249749529841) (1612092466185077030049009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P04LogY ^ 2) = (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) := pow_two q11EdgeS003G032082P04LogY
  have hBridge8 : (q11EdgeS003G032082P04LogY ^ 2) = N3.frac (28957966983249749529841) (1612092466185077030049009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P04LogH0 = N3.frac (1405756466701354979134353766356490429405074309763256968401415451980764821707679199037755749297741544874057664429434790852036) (1397298576871623264871123531462559413218088373932683410760961270437158864425706995031206835338959537411802343621386096352955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P04LogH1 = N3.frac (292074710722062734024941050692770593591213634525417938849608281156532193886656036574421608428831641) (866760813154997864625919364807290716420119293356486034827614210453533277841337891422197115307621995) := rfl
  have hInt19 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (866760813154997864625919364807290716420119293356486034827614210453533277841337891422197115307621995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1397298576871623264871123531462559413218088373932683410760961270437158864425706995031206835338959537411802343621386096352955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28957966983249749529841 : Int) * (292074710722062734024941050692770593591213634525417938849608281156532193886656036574421608428831641 : Int) * (1397298576871623264871123531462559413218088373932683410760961270437158864425706995031206835338959537411802343621386096352955 : Int) = (8457889829731714263230234893931016186985935830573557640454181543605957281972204006548913958782007462255320808048694499081 : Int) * 1612092466185077030049009 * 866760813154997864625919364807290716420119293356486034827614210453533277841337891422197115307621995 := rfl
  have hBridge23 : ((q11EdgeS003G032082P04LogY ^ 2) * q11EdgeS003G032082P04LogH1) = N3.frac (8457889829731714263230234893931016186985935830573557640454181543605957281972204006548913958782007462255320808048694499081) (1397298576871623264871123531462559413218088373932683410760961270437158864425706995031206835338959537411802343621386096352955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1397298576871623264871123531462559413218088373932683410760961270437158864425706995031206835338959537411802343621386096352955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1397298576871623264871123531462559413218088373932683410760961270437158864425706995031206835338959537411802343621386096352955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1397298576871623264871123531462559413218088373932683410760961270437158864425706995031206835338959537411802343621386096352955 + (8457889829731714263230234893931016186985935830573557640454181543605957281972204006548913958782007462255320808048694499081 : Int) * 1) * (1397298576871623264871123531462559413218088373932683410760961270437158864425706995031206835338959537411802343621386096352955 : Int) = (1405756466701354979134353766356490429405074309763256968401415451980764821707679199037755749297741544874057664429434790852036 : Int) * 1 * 1397298576871623264871123531462559413218088373932683410760961270437158864425706995031206835338959537411802343621386096352955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082P04LogY ^ 2) * q11EdgeS003G032082P04LogH1)) = N3.frac (1405756466701354979134353766356490429405074309763256968401415451980764821707679199037755749297741544874057664429434790852036) (1397298576871623264871123531462559413218088373932683410760961270437158864425706995031206835338959537411802343621386096352955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1397298576871623264871123531462559413218088373932683410760961270437158864425706995031206835338959537411802343621386096352955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1397298576871623264871123531462559413218088373932683410760961270437158864425706995031206835338959537411802343621386096352955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1405756466701354979134353766356490429405074309763256968401415451980764821707679199037755749297741544874057664429434790852036 : Int) * 1397298576871623264871123531462559413218088373932683410760961270437158864425706995031206835338959537411802343621386096352955 = (1405756466701354979134353766356490429405074309763256968401415451980764821707679199037755749297741544874057664429434790852036 : Int) * 1397298576871623264871123531462559413218088373932683410760961270437158864425706995031206835338959537411802343621386096352955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082P04LogY ^ 2) * q11EdgeS003G032082P04LogH1)) = q11EdgeS003G032082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P04LogY ^ 2) 0 5 q11EdgeS003G032082P04LogH1 q11EdgeS003G032082P04LogH0 q11EdgeS003G032082P04LogH1_exact hBridge32
theorem q11EdgeS003G032082P04LogP0_exact : (q11EdgeS003G032082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G032082P04LogP0 := by
  have hBridge1 : q11EdgeS003G032082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G032082P04LogP1_exact : (q11EdgeS003G032082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G032082P04LogP1 := by
  have hBridge1 : q11EdgeS003G032082P04LogP1 = N3.frac (28957966983249749529841) (1612092466185077030049009) := rfl
  have hBridge2 : q11EdgeS003G032082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082P04LogY = N3.frac (170170405721) (1269682033497) := rfl
  have hInt4 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170170405721 : Int) * (170170405721 : Int) * (1612092466185077030049009 : Int) = (28957966983249749529841 : Int) * 1269682033497 * 1269682033497 := rfl
  have hBridge8 : (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) = N3.frac (28957966983249749529841) (1612092466185077030049009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P04LogY ^ 2) = (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) := pow_two q11EdgeS003G032082P04LogY
  have hBridge10 : (q11EdgeS003G032082P04LogY ^ 2) = N3.frac (28957966983249749529841) (1612092466185077030049009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28957966983249749529841 : Int) * (1612092466185077030049009 : Int) = (28957966983249749529841 : Int) * 1 * 1612092466185077030049009 := rfl
  have hBridge15 : (q11EdgeS003G032082P04LogP0 * (q11EdgeS003G032082P04LogY ^ 2)) = N3.frac (28957966983249749529841) (1612092466185077030049009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28957966983249749529841 : Int) * 1612092466185077030049009 = (28957966983249749529841 : Int) * 1612092466185077030049009 := rfl
  have hBridge19 : (q11EdgeS003G032082P04LogP0 * (q11EdgeS003G032082P04LogY ^ 2)) = q11EdgeS003G032082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P04LogY ^ 2) 0 q11EdgeS003G032082P04LogP0 q11EdgeS003G032082P04LogP1 q11EdgeS003G032082P04LogP0_exact hBridge19
theorem q11EdgeS003G032082P04LogP2_exact : (q11EdgeS003G032082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G032082P04LogP2 := by
  have hBridge1 : q11EdgeS003G032082P04LogP2 = N3.frac (838563851802982599567373277307061800549485281) (2598842119530683727577579546384149780328941882081) := rfl
  have hBridge2 : q11EdgeS003G032082P04LogP1 = N3.frac (28957966983249749529841) (1612092466185077030049009) := rfl
  have hBridge3 : q11EdgeS003G032082P04LogY = N3.frac (170170405721) (1269682033497) := rfl
  have hInt4 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170170405721 : Int) * (170170405721 : Int) * (1612092466185077030049009 : Int) = (28957966983249749529841 : Int) * 1269682033497 * 1269682033497 := rfl
  have hBridge8 : (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) = N3.frac (28957966983249749529841) (1612092466185077030049009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P04LogY ^ 2) = (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) := pow_two q11EdgeS003G032082P04LogY
  have hBridge10 : (q11EdgeS003G032082P04LogY ^ 2) = N3.frac (28957966983249749529841) (1612092466185077030049009) := hBridge9.trans hBridge8
  have hInt11 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2598842119530683727577579546384149780328941882081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28957966983249749529841 : Int) * (28957966983249749529841 : Int) * (2598842119530683727577579546384149780328941882081 : Int) = (838563851802982599567373277307061800549485281 : Int) * 1612092466185077030049009 * 1612092466185077030049009 := rfl
  have hBridge15 : (q11EdgeS003G032082P04LogP1 * (q11EdgeS003G032082P04LogY ^ 2)) = N3.frac (838563851802982599567373277307061800549485281) (2598842119530683727577579546384149780328941882081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2598842119530683727577579546384149780328941882081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2598842119530683727577579546384149780328941882081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (838563851802982599567373277307061800549485281 : Int) * 2598842119530683727577579546384149780328941882081 = (838563851802982599567373277307061800549485281 : Int) * 2598842119530683727577579546384149780328941882081 := rfl
  have hBridge19 : (q11EdgeS003G032082P04LogP1 * (q11EdgeS003G032082P04LogY ^ 2)) = q11EdgeS003G032082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P04LogY ^ 2) 1 q11EdgeS003G032082P04LogP1 q11EdgeS003G032082P04LogP2 q11EdgeS003G032082P04LogP1_exact hBridge19
theorem q11EdgeS003G032082P04LogP3_exact : (q11EdgeS003G032082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G032082P04LogP3 := by
  have hBridge1 : q11EdgeS003G032082P04LogP3 = N3.frac (24283104333857506066924958352697854219063312024118842087384299770321) (4189573801699872674105623008847052198522217486261814284908302812128907729) := rfl
  have hBridge2 : q11EdgeS003G032082P04LogP2 = N3.frac (838563851802982599567373277307061800549485281) (2598842119530683727577579546384149780328941882081) := rfl
  have hBridge3 : q11EdgeS003G032082P04LogY = N3.frac (170170405721) (1269682033497) := rfl
  have hInt4 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170170405721 : Int) * (170170405721 : Int) * (1612092466185077030049009 : Int) = (28957966983249749529841 : Int) * 1269682033497 * 1269682033497 := rfl
  have hBridge8 : (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) = N3.frac (28957966983249749529841) (1612092466185077030049009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P04LogY ^ 2) = (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) := pow_two q11EdgeS003G032082P04LogY
  have hBridge10 : (q11EdgeS003G032082P04LogY ^ 2) = N3.frac (28957966983249749529841) (1612092466185077030049009) := hBridge9.trans hBridge8
  have hInt11 : (2598842119530683727577579546384149780328941882081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4189573801699872674105623008847052198522217486261814284908302812128907729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (838563851802982599567373277307061800549485281 : Int) * (28957966983249749529841 : Int) * (4189573801699872674105623008847052198522217486261814284908302812128907729 : Int) = (24283104333857506066924958352697854219063312024118842087384299770321 : Int) * 2598842119530683727577579546384149780328941882081 * 1612092466185077030049009 := rfl
  have hBridge15 : (q11EdgeS003G032082P04LogP2 * (q11EdgeS003G032082P04LogY ^ 2)) = N3.frac (24283104333857506066924958352697854219063312024118842087384299770321) (4189573801699872674105623008847052198522217486261814284908302812128907729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4189573801699872674105623008847052198522217486261814284908302812128907729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4189573801699872674105623008847052198522217486261814284908302812128907729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24283104333857506066924958352697854219063312024118842087384299770321 : Int) * 4189573801699872674105623008847052198522217486261814284908302812128907729 = (24283104333857506066924958352697854219063312024118842087384299770321 : Int) * 4189573801699872674105623008847052198522217486261814284908302812128907729 := rfl
  have hBridge19 : (q11EdgeS003G032082P04LogP2 * (q11EdgeS003G032082P04LogY ^ 2)) = q11EdgeS003G032082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P04LogY ^ 2) 2 q11EdgeS003G032082P04LogP2 q11EdgeS003G032082P04LogP3 q11EdgeS003G032082P04LogP2_exact hBridge19
theorem q11EdgeS003G032082P04LogP4_exact : (q11EdgeS003G032082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G032082P04LogP4 := by
  have hBridge1 : q11EdgeS003G032082P04LogP4 = N3.frac (703189333550654563603195993954177844879797433726200949232101316445163553216665674035648961) (6753980362246736607474696349147719868208721766414176894760630211326233333828606946146990508890561) := rfl
  have hBridge2 : q11EdgeS003G032082P04LogP3 = N3.frac (24283104333857506066924958352697854219063312024118842087384299770321) (4189573801699872674105623008847052198522217486261814284908302812128907729) := rfl
  have hBridge3 : q11EdgeS003G032082P04LogY = N3.frac (170170405721) (1269682033497) := rfl
  have hInt4 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170170405721 : Int) * (170170405721 : Int) * (1612092466185077030049009 : Int) = (28957966983249749529841 : Int) * 1269682033497 * 1269682033497 := rfl
  have hBridge8 : (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) = N3.frac (28957966983249749529841) (1612092466185077030049009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P04LogY ^ 2) = (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) := pow_two q11EdgeS003G032082P04LogY
  have hBridge10 : (q11EdgeS003G032082P04LogY ^ 2) = N3.frac (28957966983249749529841) (1612092466185077030049009) := hBridge9.trans hBridge8
  have hInt11 : (4189573801699872674105623008847052198522217486261814284908302812128907729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6753980362246736607474696349147719868208721766414176894760630211326233333828606946146990508890561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24283104333857506066924958352697854219063312024118842087384299770321 : Int) * (28957966983249749529841 : Int) * (6753980362246736607474696349147719868208721766414176894760630211326233333828606946146990508890561 : Int) = (703189333550654563603195993954177844879797433726200949232101316445163553216665674035648961 : Int) * 4189573801699872674105623008847052198522217486261814284908302812128907729 * 1612092466185077030049009 := rfl
  have hBridge15 : (q11EdgeS003G032082P04LogP3 * (q11EdgeS003G032082P04LogY ^ 2)) = N3.frac (703189333550654563603195993954177844879797433726200949232101316445163553216665674035648961) (6753980362246736607474696349147719868208721766414176894760630211326233333828606946146990508890561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6753980362246736607474696349147719868208721766414176894760630211326233333828606946146990508890561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6753980362246736607474696349147719868208721766414176894760630211326233333828606946146990508890561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (703189333550654563603195993954177844879797433726200949232101316445163553216665674035648961 : Int) * 6753980362246736607474696349147719868208721766414176894760630211326233333828606946146990508890561 = (703189333550654563603195993954177844879797433726200949232101316445163553216665674035648961 : Int) * 6753980362246736607474696349147719868208721766414176894760630211326233333828606946146990508890561 := rfl
  have hBridge19 : (q11EdgeS003G032082P04LogP3 * (q11EdgeS003G032082P04LogY ^ 2)) = q11EdgeS003G032082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P04LogY ^ 2) 3 q11EdgeS003G032082P04LogP3 q11EdgeS003G032082P04LogP4 q11EdgeS003G032082P04LogP3_exact hBridge19
theorem q11EdgeS003G032082P04LogP5_exact : (q11EdgeS003G032082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G032082P04LogP5 := by
  have hBridge1 : q11EdgeS003G032082P04LogP5 = N3.frac (20362933503933250216303105210620648877314300284827885788118886169123686317849824792947974212912341352083070145201) (10888040858739921544450313232175787635465623692981948655280217691718121021499015545697715600043840551260797482764047504049) := rfl
  have hBridge2 : q11EdgeS003G032082P04LogP4 = N3.frac (703189333550654563603195993954177844879797433726200949232101316445163553216665674035648961) (6753980362246736607474696349147719868208721766414176894760630211326233333828606946146990508890561) := rfl
  have hBridge3 : q11EdgeS003G032082P04LogY = N3.frac (170170405721) (1269682033497) := rfl
  have hInt4 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170170405721 : Int) * (170170405721 : Int) * (1612092466185077030049009 : Int) = (28957966983249749529841 : Int) * 1269682033497 * 1269682033497 := rfl
  have hBridge8 : (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) = N3.frac (28957966983249749529841) (1612092466185077030049009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P04LogY ^ 2) = (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) := pow_two q11EdgeS003G032082P04LogY
  have hBridge10 : (q11EdgeS003G032082P04LogY ^ 2) = N3.frac (28957966983249749529841) (1612092466185077030049009) := hBridge9.trans hBridge8
  have hInt11 : (6753980362246736607474696349147719868208721766414176894760630211326233333828606946146990508890561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10888040858739921544450313232175787635465623692981948655280217691718121021499015545697715600043840551260797482764047504049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (703189333550654563603195993954177844879797433726200949232101316445163553216665674035648961 : Int) * (28957966983249749529841 : Int) * (10888040858739921544450313232175787635465623692981948655280217691718121021499015545697715600043840551260797482764047504049 : Int) = (20362933503933250216303105210620648877314300284827885788118886169123686317849824792947974212912341352083070145201 : Int) * 6753980362246736607474696349147719868208721766414176894760630211326233333828606946146990508890561 * 1612092466185077030049009 := rfl
  have hBridge15 : (q11EdgeS003G032082P04LogP4 * (q11EdgeS003G032082P04LogY ^ 2)) = N3.frac (20362933503933250216303105210620648877314300284827885788118886169123686317849824792947974212912341352083070145201) (10888040858739921544450313232175787635465623692981948655280217691718121021499015545697715600043840551260797482764047504049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10888040858739921544450313232175787635465623692981948655280217691718121021499015545697715600043840551260797482764047504049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10888040858739921544450313232175787635465623692981948655280217691718121021499015545697715600043840551260797482764047504049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20362933503933250216303105210620648877314300284827885788118886169123686317849824792947974212912341352083070145201 : Int) * 10888040858739921544450313232175787635465623692981948655280217691718121021499015545697715600043840551260797482764047504049 = (20362933503933250216303105210620648877314300284827885788118886169123686317849824792947974212912341352083070145201 : Int) * 10888040858739921544450313232175787635465623692981948655280217691718121021499015545697715600043840551260797482764047504049 := rfl
  have hBridge19 : (q11EdgeS003G032082P04LogP4 * (q11EdgeS003G032082P04LogY ^ 2)) = q11EdgeS003G032082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P04LogY ^ 2) 4 q11EdgeS003G032082P04LogP4 q11EdgeS003G032082P04LogP5 q11EdgeS003G032082P04LogP4_exact hBridge19
theorem q11EdgeS003G032082P04LogP6_exact : (q11EdgeS003G032082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G032082P04LogP6 := by
  have hBridge1 : q11EdgeS003G032082P04LogP6 = N3.frac (589669156089009193468373804975296723206804389698709003476963296225407800000095308175382006722333974878895372822032822913322773352443041) (17552528639889924040427280289256557805302846972125699977597335711959802324218060612329183370505552356312699645979145572061683921495085098595937441) := rfl
  have hBridge2 : q11EdgeS003G032082P04LogP5 = N3.frac (20362933503933250216303105210620648877314300284827885788118886169123686317849824792947974212912341352083070145201) (10888040858739921544450313232175787635465623692981948655280217691718121021499015545697715600043840551260797482764047504049) := rfl
  have hBridge3 : q11EdgeS003G032082P04LogY = N3.frac (170170405721) (1269682033497) := rfl
  have hInt4 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170170405721 : Int) * (170170405721 : Int) * (1612092466185077030049009 : Int) = (28957966983249749529841 : Int) * 1269682033497 * 1269682033497 := rfl
  have hBridge8 : (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) = N3.frac (28957966983249749529841) (1612092466185077030049009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P04LogY ^ 2) = (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) := pow_two q11EdgeS003G032082P04LogY
  have hBridge10 : (q11EdgeS003G032082P04LogY ^ 2) = N3.frac (28957966983249749529841) (1612092466185077030049009) := hBridge9.trans hBridge8
  have hInt11 : (10888040858739921544450313232175787635465623692981948655280217691718121021499015545697715600043840551260797482764047504049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17552528639889924040427280289256557805302846972125699977597335711959802324218060612329183370505552356312699645979145572061683921495085098595937441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20362933503933250216303105210620648877314300284827885788118886169123686317849824792947974212912341352083070145201 : Int) * (28957966983249749529841 : Int) * (17552528639889924040427280289256557805302846972125699977597335711959802324218060612329183370505552356312699645979145572061683921495085098595937441 : Int) = (589669156089009193468373804975296723206804389698709003476963296225407800000095308175382006722333974878895372822032822913322773352443041 : Int) * 10888040858739921544450313232175787635465623692981948655280217691718121021499015545697715600043840551260797482764047504049 * 1612092466185077030049009 := rfl
  have hBridge15 : (q11EdgeS003G032082P04LogP5 * (q11EdgeS003G032082P04LogY ^ 2)) = N3.frac (589669156089009193468373804975296723206804389698709003476963296225407800000095308175382006722333974878895372822032822913322773352443041) (17552528639889924040427280289256557805302846972125699977597335711959802324218060612329183370505552356312699645979145572061683921495085098595937441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17552528639889924040427280289256557805302846972125699977597335711959802324218060612329183370505552356312699645979145572061683921495085098595937441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17552528639889924040427280289256557805302846972125699977597335711959802324218060612329183370505552356312699645979145572061683921495085098595937441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (589669156089009193468373804975296723206804389698709003476963296225407800000095308175382006722333974878895372822032822913322773352443041 : Int) * 17552528639889924040427280289256557805302846972125699977597335711959802324218060612329183370505552356312699645979145572061683921495085098595937441 = (589669156089009193468373804975296723206804389698709003476963296225407800000095308175382006722333974878895372822032822913322773352443041 : Int) * 17552528639889924040427280289256557805302846972125699977597335711959802324218060612329183370505552356312699645979145572061683921495085098595937441 := rfl
  have hBridge19 : (q11EdgeS003G032082P04LogP5 * (q11EdgeS003G032082P04LogY ^ 2)) = q11EdgeS003G032082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P04LogY ^ 2) 5 q11EdgeS003G032082P04LogP5 q11EdgeS003G032082P04LogP6 q11EdgeS003G032082P04LogP5_exact hBridge19
def q11EdgeS003G032082P04LogPositive : QI := ⟨((529316832619 : Rat) / 549755813888), ((264658416315 : Rat) / 274877906944)⟩
theorem q11EdgeS003G032082P04LogPositive_exact : logPos q11EdgeS003G032082P04LogArgument q11EdgeS003G032082P04LogK = q11EdgeS003G032082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G032082P04LogArgument q11EdgeS003G032082P04LogK q11EdgeS003G032082P04LogDown q11EdgeS003G032082P04LogUp q11EdgeS003G032082P04LogY q11EdgeS003G032082P04LogH0 q11EdgeS003G032082P04LogP6 q11EdgeS003G032082P04LogPositive
    q11EdgeS003G032082P04LogDown_exact q11EdgeS003G032082P04LogUp_exact q11EdgeS003G032082P04LogY_exact q11EdgeS003G032082P04LogH0_exact q11EdgeS003G032082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P04LogDown = N3.frac (719926219609) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G032082P04LogUp = N3.frac (1439852439219) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G032082P04LogY = N3.frac (170170405721) (1269682033497) := rfl
  have hBridge7 : q11EdgeS003G032082P04LogH0 = N3.frac (1405756466701354979134353766356490429405074309763256968401415451980764821707679199037755749297741544874057664429434790852036) (1397298576871623264871123531462559413218088373932683410760961270437158864425706995031206835338959537411802343621386096352955) := rfl
  have hBridge8 : q11EdgeS003G032082P04LogP6 = N3.frac (589669156089009193468373804975296723206804389698709003476963296225407800000095308175382006722333974878895372822032822913322773352443041) (17552528639889924040427280289256557805302846972125699977597335711959802324218060612329183370505552356312699645979145572061683921495085098595937441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (719926219609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 719926219608 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G032082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1269682033497 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269682033496 rfl
  have hInt15 : (0 : Int) * 1269682033497 ≤ (170170405721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170170405721 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G032082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1397298576871623264871123531462559413218088373932683410760961270437158864425706995031206835338959537411802343621386096352955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1774124898484826799656862371062470294294921547357903599964895038031112417135270990533119969667176186729219647937031845875182679844933635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170170405721 : Int) * (1405756466701354979134353766356490429405074309763256968401415451980764821707679199037755749297741544874057664429434790852036 : Int) * (1774124898484826799656862371062470294294921547357903599964895038031112417135270990533119969667176186729219647937031845875182679844933635 : Int) = (239218148283489003339736469790028416293515003948567469771249344254245342797879997361567208655297039520215720603506588334003745398897956 : Int) * 1269682033497 * 1397298576871623264871123531462559413218088373932683410760961270437158864425706995031206835338959537411802343621386096352955 := rfl
  have hBridge21 : (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogH0) = N3.frac (239218148283489003339736469790028416293515003948567469771249344254245342797879997361567208655297039520215720603506588334003745398897956) (1774124898484826799656862371062470294294921547357903599964895038031112417135270990533119969667176186729219647937031845875182679844933635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1774124898484826799656862371062470294294921547357903599964895038031112417135270990533119969667176186729219647937031845875182679844933635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1774124898484826799656862371062470294294921547357903599964895038031112417135270990533119969667176186729219647937031845875182679844933635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (239218148283489003339736469790028416293515003948567469771249344254245342797879997361567208655297039520215720603506588334003745398897956 : Int) * (1774124898484826799656862371062470294294921547357903599964895038031112417135270990533119969667176186729219647937031845875182679844933635 : Int) = (478436296566978006679472939580056832587030007897134939542498688508490685595759994723134417310594079040431441207013176668007490797795912 : Int) * 1 * 1774124898484826799656862371062470294294921547357903599964895038031112417135270990533119969667176186729219647937031845875182679844933635 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogH0)) = N3.frac (478436296566978006679472939580056832587030007897134939542498688508490685595759994723134417310594079040431441207013176668007490797795912) (1774124898484826799656862371062470294294921547357903599964895038031112417135270990533119969667176186729219647937031845875182679844933635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17552528639889924040427280289256557805302846972125699977597335711959802324218060612329183370505552356312699645979145572061683921495085098595937441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (22286130256509770385890575674416452676579446153491968024250312551010500078135334088715718531420886088692308391312593549589862192161948956476352589631878461177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170170405721 : Int) * (589669156089009193468373804975296723206804389698709003476963296225407800000095308175382006722333974878895372822032822913322773352443041 : Int) * (22286130256509770385890575674416452676579446153491968024250312551010500078135334088715718531420886088692308391312593549589862192161948956476352589631878461177 : Int) = (100344239532826372041412153574734771770463739182913104071590443795703153194694242430873284308102721897204247433434882203139081557614159613513037561 : Int) * 1269682033497 * 17552528639889924040427280289256557805302846972125699977597335711959802324218060612329183370505552356312699645979145572061683921495085098595937441 := rfl
  have hBridge31 : (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogP6) = N3.frac (100344239532826372041412153574734771770463739182913104071590443795703153194694242430873284308102721897204247433434882203139081557614159613513037561) (22286130256509770385890575674416452676579446153491968024250312551010500078135334088715718531420886088692308391312593549589862192161948956476352589631878461177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1269682033497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (170170405721 : Int) * (170170405721 : Int) * (1612092466185077030049009 : Int) = (28957966983249749529841 : Int) * 1269682033497 * 1269682033497 := rfl
  have hBridge36 : (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) = N3.frac (28957966983249749529841) (1612092466185077030049009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G032082P04LogY ^ 2) = (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogY) := pow_two q11EdgeS003G032082P04LogY
  have hBridge38 : (q11EdgeS003G032082P04LogY ^ 2) = N3.frac (28957966983249749529841) (1612092466185077030049009) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1612092466185077030049009 - (28957966983249749529841 : Int) * 1) * (1612092466185077030049009 : Int) = (1583134499201827280519168 : Int) * 1 * 1612092466185077030049009 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G032082P04LogY ^ 2)) = N3.frac (1583134499201827280519168) (1612092466185077030049009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (22286130256509770385890575674416452676579446153491968024250312551010500078135334088715718531420886088692308391312593549589862192161948956476352589631878461177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1612092466185077030049009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (21885805189747550167317489126750826228606100222017118967941791352749106961911819660696558443226726432158450125648688203461117947763584652489723250875043938304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1583134499201827280519168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (100344239532826372041412153574734771770463739182913104071590443795703153194694242430873284308102721897204247433434882203139081557614159613513037561 : Int) * 1612092466185077030049009 * (21885805189747550167317489126750826228606100222017118967941791352749106961911819660696558443226726432158450125648688203461117947763584652489723250875043938304 : Int) = (100344239532826372041412153574734771770463739182913104071590443795703153194694242430873284308102721897204247433434882203139081557614159613513037561 : Int) * 22286130256509770385890575674416452676579446153491968024250312551010500078135334088715718531420886088692308391312593549589862192161948956476352589631878461177 * (1583134499201827280519168 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogP6) / ((1 : Rat) - (q11EdgeS003G032082P04LogY ^ 2))) = N3.frac (100344239532826372041412153574734771770463739182913104071590443795703153194694242430873284308102721897204247433434882203139081557614159613513037561) (21885805189747550167317489126750826228606100222017118967941791352749106961911819660696558443226726432158450125648688203461117947763584652489723250875043938304) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21885805189747550167317489126750826228606100222017118967941791352749106961911819660696558443226726432158450125648688203461117947763584652489723250875043938304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10942902594873775083658744563375413114303050111008559483970895676374553480955909830348279221613363216079225062824344101730558973881792326244861625437521969152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (100344239532826372041412153574734771770463739182913104071590443795703153194694242430873284308102721897204247433434882203139081557614159613513037561 : Int) * (10942902594873775083658744563375413114303050111008559483970895676374553480955909830348279221613363216079225062824344101730558973881792326244861625437521969152 : Int) = (100344239532826372041412153574734771770463739182913104071590443795703153194694242430873284308102721897204247433434882203139081557614159613513037561 : Int) * 1 * 21885805189747550167317489126750826228606100222017118967941791352749106961911819660696558443226726432158450125648688203461117947763584652489723250875043938304 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogP6) / ((1 : Rat) - (q11EdgeS003G032082P04LogY ^ 2)))) = N3.frac (100344239532826372041412153574734771770463739182913104071590443795703153194694242430873284308102721897204247433434882203139081557614159613513037561) (10942902594873775083658744563375413114303050111008559483970895676374553480955909830348279221613363216079225062824344101730558973881792326244861625437521969152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G032082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G032082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G032082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G032082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1439852439219 : Int) * 549755813888 - (719926219609 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G032082P04LogUp - q11EdgeS003G032082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1439852439218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (719926219609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1439852439218 : Int) = (1 : Int) * 1099511627776 * (719926219609 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G032082P04LogUp - q11EdgeS003G032082P04LogDown) / q11EdgeS003G032082P04LogDown) = N3.frac (1) (1439852439218) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1774124898484826799656862371062470294294921547357903599964895038031112417135270990533119969667176186729219647937031845875182679844933635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (10942902594873775083658744563375413114303050111008559483970895676374553480955909830348279221613363216079225062824344101730558973881792326244861625437521969152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4213017499026403407208616656899534049006674292738295401328794835404203090168025284684087500321144838190501649187372479166265204944490045604271725793445958123520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((478436296566978006679472939580056832587030007897134939542498688508490685595759994723134417310594079040431441207013176668007490797795912 : Int) * 10942902594873775083658744563375413114303050111008559483970895676374553480955909830348279221613363216079225062824344101730558973881792326244861625437521969152 - (100344239532826372041412153574734771770463739182913104071590443795703153194694242430873284308102721897204247433434882203139081557614159613513037561 : Int) * 1774124898484826799656862371062470294294921547357903599964895038031112417135270990533119969667176186729219647937031845875182679844933635) * (4213017499026403407208616656899534049006674292738295401328794835404203090168025284684087500321144838190501649187372479166265204944490045604271725793445958123520 : Int) = (1136143510109676932559313901629289176448742780837198472635792570263657427815323146317476058142856358803343748682958197783015508019854113460451118393681682600839 : Int) * 1774124898484826799656862371062470294294921547357903599964895038031112417135270990533119969667176186729219647937031845875182679844933635 * 10942902594873775083658744563375413114303050111008559483970895676374553480955909830348279221613363216079225062824344101730558973881792326244861625437521969152 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogP6) / ((1 : Rat) - (q11EdgeS003G032082P04LogY ^ 2))))) = N3.frac (1136143510109676932559313901629289176448742780837198472635792570263657427815323146317476058142856358803343748682958197783015508019854113460451118393681682600839) (4213017499026403407208616656899534049006674292738295401328794835404203090168025284684087500321144838190501649187372479166265204944490045604271725793445958123520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G032082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4213017499026403407208616656899534049006674292738295401328794835404203090168025284684087500321144838190501649187372479166265204944490045604271725793445958123520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (401784658339157429428922334375337033177058629297093906529311641254825886742403534382256269485582813090372242850053069988848228926133160171916172580093952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1136143510109676932559313901629289176448742780837198472635792570263657427815323146317476058142856358803343748682958197783015508019854113460451118393681682600839 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4213017499026403407208616656899534049006674292738295401328794835404203090168025284684087500321144838190501649187372479166265204944490045604271725793445958123520) * (401784658339157429428922334375337033177058629297093906529311641254825886742403534382256269485582813090372242850053069988848228926133160171916172580093952000000000000000000000 : Int) = (386846991654352244079583469501716675572190340898648403779916707794651525208920830168856713143922604010607891358450657622470193425677700183872876927976835555354180958341830359 : Int) * 4213017499026403407208616656899534049006674292738295401328794835404203090168025284684087500321144838190501649187372479166265204944490045604271725793445958123520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogP6) / ((1 : Rat) - (q11EdgeS003G032082P04LogY ^ 2))))) + ((q11EdgeS003G032082P04LogK : Rat) * L2.lo)) = N3.frac (386846991654352244079583469501716675572190340898648403779916707794651525208920830168856713143922604010607891358450657622470193425677700183872876927976835555354180958341830359) (401784658339157429428922334375337033177058629297093906529311641254825886742403534382256269485582813090372242850053069988848228926133160171916172580093952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1774124898484826799656862371062470294294921547357903599964895038031112417135270990533119969667176186729219647937031845875182679844933635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (10942902594873775083658744563375413114303050111008559483970895676374553480955909830348279221613363216079225062824344101730558973881792326244861625437521969152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4213017499026403407208616656899534049006674292738295401328794835404203090168025284684087500321144838190501649187372479166265204944490045604271725793445958123520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((478436296566978006679472939580056832587030007897134939542498688508490685595759994723134417310594079040431441207013176668007490797795912 : Int) * 10942902594873775083658744563375413114303050111008559483970895676374553480955909830348279221613363216079225062824344101730558973881792326244861625437521969152 + (100344239532826372041412153574734771770463739182913104071590443795703153194694242430873284308102721897204247433434882203139081557614159613513037561 : Int) * 1774124898484826799656862371062470294294921547357903599964895038031112417135270990533119969667176186729219647937031845875182679844933635) * (4213017499026403407208616656899534049006674292738295401328794835404203090168025284684087500321144838190501649187372479166265204944490045604271725793445958123520 : Int) = (1136143510186941996999590208101176534701288555100455551806635660398782069538014574277390624814628787720582844543805468306760367316271206259814021296086721522809 : Int) * 1774124898484826799656862371062470294294921547357903599964895038031112417135270990533119969667176186729219647937031845875182679844933635 * 10942902594873775083658744563375413114303050111008559483970895676374553480955909830348279221613363216079225062824344101730558973881792326244861625437521969152 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogP6) / ((1 : Rat) - (q11EdgeS003G032082P04LogY ^ 2))))) = N3.frac (1136143510186941996999590208101176534701288555100455551806635660398782069538014574277390624814628787720582844543805468306760367316271206259814021296086721522809) (4213017499026403407208616656899534049006674292738295401328794835404203090168025284684087500321144838190501649187372479166265204944490045604271725793445958123520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4213017499026403407208616656899534049006674292738295401328794835404203090168025284684087500321144838190501649187372479166265204944490045604271725793445958123520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1439852439218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4213017499026403407208616656899534049006674292738295401328794835404203090168025284684087500321144838190501649187372479166265204944490045604271725793445958123520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1136143510186941996999590208101176534701288555100455551806635660398782069538014574277390624814628787720582844543805468306760367316271206259814021296086721522809 : Int) * 1439852439218 + (1 : Int) * 4213017499026403407208616656899534049006674292738295401328794835404203090168025284684087500321144838190501649187372479166265204944490045604271725793445958123520) * (4213017499026403407208616656899534049006674292738295401328794835404203090168025284684087500321144838190501649187372479166265204944490045604271725793445958123520 : Int) = (1136143510189868003432106682106968752777072104548251334241754218287666507657598435037235296397004701656415817494847511543428598604083464349270518568515035491449 : Int) * 4213017499026403407208616656899534049006674292738295401328794835404203090168025284684087500321144838190501649187372479166265204944490045604271725793445958123520 * 1439852439218 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogP6) / ((1 : Rat) - (q11EdgeS003G032082P04LogY ^ 2))))) + ((q11EdgeS003G032082P04LogUp - q11EdgeS003G032082P04LogDown) / q11EdgeS003G032082P04LogDown)) = N3.frac (1136143510189868003432106682106968752777072104548251334241754218287666507657598435037235296397004701656415817494847511543428598604083464349270518568515035491449) (4213017499026403407208616656899534049006674292738295401328794835404203090168025284684087500321144838190501649187372479166265204944490045604271725793445958123520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G032082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4213017499026403407208616656899534049006674292738295401328794835404203090168025284684087500321144838190501649187372479166265204944490045604271725793445958123520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (401784658339157429428922334375337033177058629297093906529311641254825886742403534382256269485582813090372242850053069988848228926133160171916172580093952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1136143510189868003432106682106968752777072104548251334241754218287666507657598435037235296397004701656415817494847511543428598604083464349270518568515035491449 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4213017499026403407208616656899534049006674292738295401328794835404203090168025284684087500321144838190501649187372479166265204944490045604271725793445958123520) * (401784658339157429428922334375337033177058629297093906529311641254825886742403534382256269485582813090372242850053069988848228926133160171916172580093952000000000000000000000 : Int) = (386846991661999860549634834207441962030733921942650211532046102546843772146062638064055863357575822102358623428630640627860703244080631718447925887687704670822613549378955561 : Int) * 4213017499026403407208616656899534049006674292738295401328794835404203090168025284684087500321144838190501649187372479166265204944490045604271725793445958123520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogP6) / ((1 : Rat) - (q11EdgeS003G032082P04LogY ^ 2))))) + ((q11EdgeS003G032082P04LogUp - q11EdgeS003G032082P04LogDown) / q11EdgeS003G032082P04LogDown)) + ((q11EdgeS003G032082P04LogK : Rat) * L2.hi)) = N3.frac (386846991661999860549634834207441962030733921942650211532046102546843772146062638064055863357575822102358623428630640627860703244080631718447925887687704670822613549378955561) (401784658339157429428922334375337033177058629297093906529311641254825886742403534382256269485582813090372242850053069988848228926133160171916172580093952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (401784658339157429428922334375337033177058629297093906529311641254825886742403534382256269485582813090372242850053069988848228926133160171916172580093952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1058633665238 : Int) * 401784658339157429428922334375337033177058629297093906529311641254825886742403534382256269485582813090372242850053069988848228926133160171916172580093952000000000000000000000 ≤ (386846991654352244079583469501716675572190340898648403779916707794651525208920830168856713143922604010607891358450657622470193425677700183872876927976835555354180958341830359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145731829782903395692108960955913370378403187359368182258547591507514898539386892052246677024695420670725730751324073331221689866821442782509251732507881713689543855344451584 rfl
  have hInt114 : (386846991654352244079583469501716675572190340898648403779916707794651525208920830168856713143922604010607891358450657622470193425677700183872876927976835555354180958341830359 : Int) * 1099511627776 < ((1058633665238 : Int)+1) * 401784658339157429428922334375337033177058629297093906529311641254825886742403534382256269485582813090372242850053069988848228926133160171916172580093952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256052828556254033736813373419423662798655441937725724270764049747310988203016642330009592460887392419646512098728996657626539059311717389406920847586070286310456144655548415 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogP6) / ((1 : Rat) - (q11EdgeS003G032082P04LogY ^ 2))))) + ((q11EdgeS003G032082P04LogK : Rat) * L2.lo))) = N3.frac (1058633665238) 1099511627776 := root129_rdn_cert (1058633665238 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (401784658339157429428922334375337033177058629297093906529311641254825886742403534382256269485582813090372242850053069988848228926133160171916172580093952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1058633665260 : Int)-1) * 401784658339157429428922334375337033177058629297093906529311641254825886742403534382256269485582813090372242850053069988848228926133160171916172580093952000000000000000000000 < (386846991661999860549634834207441962030733921942650211532046102546843772146062638064055863357575822102358623428630640627860703244080631718447925887687704670822613549378955561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116897238253320539606984879790978809586777094750802499303572699499910828742818737130653021469036281896148014449145636540126294648918785298862771018916508628248382753877262335 rfl
  have hInt118 : (386846991661999860549634834207441962030733921942650211532046102546843772146062638064055863357575822102358623428630640627860703244080631718447925887687704670822613549378955561 : Int) * 1099511627776 ≤ (1058633665260 : Int) * 401784658339157429428922334375337033177058629297093906529311641254825886742403534382256269485582813090372242850053069988848228926133160171916172580093952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284887420085836889821937454584358223590281534546291407225738941754915057999584797251603248016546531194224228400907433448721934277214374873053401561177443371751617246122737664 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogP6) / ((1 : Rat) - (q11EdgeS003G032082P04LogY ^ 2))))) + ((q11EdgeS003G032082P04LogUp - q11EdgeS003G032082P04LogDown) / q11EdgeS003G032082P04LogDown)) + ((q11EdgeS003G032082P04LogK : Rat) * L2.hi))) = N3.frac (1058633665260) 1099511627776 := root129_rup_cert (1058633665260 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G032082P04LogPositive.lo = N3.frac (529316832619) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G032082P04LogPositive.hi = N3.frac (264658416315) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1058633665238 : Int) * 549755813888 = (529316832619 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogP6) / ((1 : Rat) - (q11EdgeS003G032082P04LogY ^ 2))))) + ((q11EdgeS003G032082P04LogK : Rat) * L2.lo))) = q11EdgeS003G032082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1058633665260 : Int) * 274877906944 = (264658416315 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G032082P04LogY * q11EdgeS003G032082P04LogP6) / ((1 : Rat) - (q11EdgeS003G032082P04LogY ^ 2))))) + ((q11EdgeS003G032082P04LogUp - q11EdgeS003G032082P04LogDown) / q11EdgeS003G032082P04LogDown)) + ((q11EdgeS003G032082P04LogK : Rat) * L2.hi))) = q11EdgeS003G032082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G032082P04LogValue : QI := ⟨((529316832619 : Rat) / 549755813888), ((264658416315 : Rat) / 274877906944)⟩
theorem q11EdgeS003G032082P04LogValue_exact : logI q11EdgeS003G032082P04LogArgument = q11EdgeS003G032082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G032082P04LogArgument q11EdgeS003G032082P04LogK q11EdgeS003G032082P04LogPositive q11EdgeS003G032082P04LogValue q11EdgeS003G032082P04LogK_exact q11EdgeS003G032082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P04LogArgument = N3.frac (4433442182225328125841514621822329560634761) (1692750276922759972597369339463394025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1692750276922759972597369339463394025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692750276922759972597369339463394024999999 rfl
  have hInt7 : (0 : Int) * 1692750276922759972597369339463394025000000 < (4433442182225328125841514621822329560634761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4433442182225328125841514621822329560634760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G032082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082P04LogPositive.lo = N3.frac (529316832619) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G032082P04LogPositive.hi = N3.frac (264658416315) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G032082P04LogValue.lo = N3.frac (529316832619) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G032082P04LogValue.hi = N3.frac (264658416315) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (529316832619 : Int) * 549755813888 = (529316832619 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G032082P04LogPositive.lo = q11EdgeS003G032082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (264658416315 : Int) * 274877906944 = (264658416315 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G032082P04LogPositive.hi = q11EdgeS003G032082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G032082P04AtanMagnitude : Rat := ((2024538156601403364931 : Rat) / 578521766825000000000)
def q11EdgeS003G032082P04AtanReduced : Rat := ((578521766825000000000 : Rat) / 2024538156601403364931)
def q11EdgeS003G032082P04AtanRatio : Rat := ((289548910698596635069 : Rat) / 8676674393230613459724)
def q11EdgeS003G032082P04AtanDown : Rat := ((4586469131 : Rat) / 137438953472)
def q11EdgeS003G032082P04AtanUp : Rat := ((36691753049 : Rat) / 1099511627776)
def q11EdgeS003G032082P04AtanIndex : Nat := 1
theorem q11EdgeS003G032082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G032082P04AtanArgument = q11EdgeS003G032082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G032082P04AtanArgument = N3.frac (2024538156601403364931) (578521766825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (0 : Int) * 578521766825000000000 ≤ (2024538156601403364931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2024538156601403364931 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G032082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G032082P04AtanMagnitude = N3.frac (2024538156601403364931) (578521766825000000000) := rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2024538156601403364931 : Int) * 578521766825000000000 = (2024538156601403364931 : Int) * 578521766825000000000 := rfl
  have hBridge11 : q11EdgeS003G032082P04AtanArgument = q11EdgeS003G032082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G032082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G032082P04AtanMagnitude = q11EdgeS003G032082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G032082P04AtanMagnitude = N3.frac (2024538156601403364931) (578521766825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt5 : (1 : Int) * 578521766825000000000 < (2024538156601403364931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1446016389776403364930 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G032082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (578521766825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2024538156601403364931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2024538156601403364931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 578521766825000000000 * (2024538156601403364931 : Int) = (578521766825000000000 : Int) * 1 * (2024538156601403364931 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G032082P04AtanMagnitude) = N3.frac (578521766825000000000) (2024538156601403364931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G032082P04AtanReduced = N3.frac (578521766825000000000) (2024538156601403364931) := rfl
  have hInt14 : (2024538156601403364931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2024538156601403364931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (578521766825000000000 : Int) * 2024538156601403364931 = (578521766825000000000 : Int) * 2024538156601403364931 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G032082P04AtanMagnitude) = q11EdgeS003G032082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G032082P04AtanIndex_exact : atIdx q11EdgeS003G032082P04AtanReduced = q11EdgeS003G032082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G032082P04AtanReduced = N3.frac (578521766825000000000) (2024538156601403364931) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2024538156601403364931 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2024538156601403364930 rfl
  have hInt12 : (1 : Int) * 2024538156601403364931 ≤ (578521766825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2603635977998596635069 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G032082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2024538156601403364931 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2024538156601403364930 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (578521766825000000000 : Int) * 8 < (3 : Int) * 2024538156601403364931 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1445440335204210094792 rfl
  have hBridge25 : q11EdgeS003G032082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G032082P04AtanIndex]
theorem q11EdgeS003G032082P04AtanRatio_exact : (q11EdgeS003G032082P04AtanReduced - (q11EdgeS003G032082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G032082P04AtanReduced * ((q11EdgeS003G032082P04AtanIndex : Rat) / 4)) = q11EdgeS003G032082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G032082P04AtanReduced = N3.frac (578521766825000000000) (2024538156601403364931) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G032082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G032082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G032082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G032082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2024538156601403364931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8098152626405613459724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((578521766825000000000 : Int) * 4 - (1 : Int) * 2024538156601403364931) * (8098152626405613459724 : Int) = (289548910698596635069 : Int) * 2024538156601403364931 * 4 := rfl
  have hBridge16 : (q11EdgeS003G032082P04AtanReduced - ((q11EdgeS003G032082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (289548910698596635069) (8098152626405613459724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2024538156601403364931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2024538156601403364931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (578521766825000000000 : Int) * (1 : Int) * (2024538156601403364931 : Int) = (144630441706250000000 : Int) * 2024538156601403364931 * 4 := rfl
  have hBridge22 : (q11EdgeS003G032082P04AtanReduced * ((q11EdgeS003G032082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (144630441706250000000) (2024538156601403364931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2024538156601403364931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2024538156601403364931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2024538156601403364931 + (144630441706250000000 : Int) * 1) * (2024538156601403364931 : Int) = (2169168598307653364931 : Int) * 1 * 2024538156601403364931 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G032082P04AtanReduced * ((q11EdgeS003G032082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2169168598307653364931) (2024538156601403364931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8098152626405613459724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2024538156601403364931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8676674393230613459724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2169168598307653364931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (289548910698596635069 : Int) * 2024538156601403364931 * (8676674393230613459724 : Int) = (289548910698596635069 : Int) * 8098152626405613459724 * (2169168598307653364931 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082P04AtanReduced - ((q11EdgeS003G032082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082P04AtanReduced * ((q11EdgeS003G032082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (289548910698596635069) (8676674393230613459724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G032082P04AtanRatio = N3.frac (289548910698596635069) (8676674393230613459724) := rfl
  have hInt35 : (8676674393230613459724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8676674393230613459724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (289548910698596635069 : Int) * 8676674393230613459724 = (289548910698596635069 : Int) * 8676674393230613459724 := rfl
  have hBridge38 : ((q11EdgeS003G032082P04AtanReduced - ((q11EdgeS003G032082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082P04AtanReduced * ((q11EdgeS003G032082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G032082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G032082P04AtanDown_exact : rdn q11EdgeS003G032082P04AtanRatio = q11EdgeS003G032082P04AtanDown := by
  have hBridge1 : q11EdgeS003G032082P04AtanRatio = N3.frac (289548910698596635069) (8676674393230613459724) := rfl
  have hInt2 : 0 < (8676674393230613459724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36691753048 : Int) * 8676674393230613459724 ≤ (289548910698596635069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8658735565814533837792 rfl
  have hInt4 : (289548910698596635069 : Int) * 1099511627776 < ((36691753048 : Int)+1) * 8676674393230613459724 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17938827416079621931 rfl
  have hBridge5 : (rdn q11EdgeS003G032082P04AtanRatio) = N3.frac (36691753048) 1099511627776 := root129_rdn_cert (36691753048 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082P04AtanDown = N3.frac (4586469131) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36691753048 : Int) * 137438953472 = (4586469131 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G032082P04AtanRatio) = q11EdgeS003G032082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G032082P04AtanUp_exact : rup q11EdgeS003G032082P04AtanRatio = q11EdgeS003G032082P04AtanUp := by
  have hBridge1 : q11EdgeS003G032082P04AtanRatio = N3.frac (289548910698596635069) (8676674393230613459724) := rfl
  have hInt2 : 0 < (8676674393230613459724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36691753049 : Int)-1) * 8676674393230613459724 < (289548910698596635069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8658735565814533837791 rfl
  have hInt4 : (289548910698596635069 : Int) * 1099511627776 ≤ (36691753049 : Int) * 8676674393230613459724 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17938827416079621932 rfl
  have hBridge5 : (rup q11EdgeS003G032082P04AtanRatio) = N3.frac (36691753049) 1099511627776 := root129_rup_cert (36691753049 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082P04AtanUp = N3.frac (36691753049) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36691753049 : Int) * 1099511627776 = (36691753049 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G032082P04AtanRatio) = q11EdgeS003G032082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G032082P04AtanH0 : Rat := ((8329913646964721152261726706773555665587006646823102568784140401007191055291694860946984708338233641429340141407997 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS003G032082P04AtanH1 : Rat := ((146950358859663548768872925605841514706532942894817413597065415196325499497848472624721569883 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS003G032082P04AtanH2 : Rat := ((4667098610030470767239920808812833737230150511063050721694418964052877 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS003G032082P04AtanH3 : Rat := ((35293812081672630602135035736128460965479464719 : Rat) / (693 * 2 ^ 148))
def q11EdgeS003G032082P04AtanH4 : Rat := ((207594803954457846346175 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G032082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082P04AtanP1 : Rat := ((21035699089615895161 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G032082P04AtanP2 : Rat := ((442500636188867000475713743507343215921 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G032082P04AtanP3 : Rat := ((9308310229832603994417278828587776144607077850620922058281 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G032082P04AtanP4 : Rat := ((195806813027552031695502011980573742846961999596473343720269343347062427878241 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G032082P04AtanP5 : Rat := ((4118933198544266073671671854814400482747758195552254943211605581743232951128545699517569129091801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G032082P04AtanP6 : Rat := ((86644639334806304997574460240497076697178261101411261417050843812265798098805777412332417453631152554159913560674961 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G032082P04AtanH6_exact : hsum (-q11EdgeS003G032082P04AtanDown ^ 2) 6 0 = q11EdgeS003G032082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G032082P04AtanDown = N3.frac (4586469131) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4586469131 : Int) * (4586469131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21035699089615895161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P04AtanDown ^ 2) = (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) := pow_two q11EdgeS003G032082P04AtanDown
  have hBridge8 : (q11EdgeS003G032082P04AtanDown ^ 2) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P04AtanDown ^ 2)) = N3.frac (-21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G032082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G032082P04AtanH5_exact : hsum (-q11EdgeS003G032082P04AtanDown ^ 2) 5 1 = q11EdgeS003G032082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G032082P04AtanDown = N3.frac (4586469131) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4586469131 : Int) * (4586469131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21035699089615895161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P04AtanDown ^ 2) = (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) := pow_two q11EdgeS003G032082P04AtanDown
  have hBridge8 : (q11EdgeS003G032082P04AtanDown ^ 2) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P04AtanDown ^ 2)) = N3.frac (-21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-21035699089615895161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P04AtanDown ^ 2)) * q11EdgeS003G032082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082P04AtanDown ^ 2)) * q11EdgeS003G032082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082P04AtanDown ^ 2)) * q11EdgeS003G032082P04AtanH6)) = q11EdgeS003G032082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P04AtanDown ^ 2) 5 0 q11EdgeS003G032082P04AtanH6 q11EdgeS003G032082P04AtanH5 q11EdgeS003G032082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1093eaea114c09a3 : q11EdgeS003G032082P04AtanH4 = N3.frac (207594803954457846346175) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G032082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P04AtanH4_exact : hsum (-q11EdgeS003G032082P04AtanDown ^ 2) 4 2 = q11EdgeS003G032082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G032082P04AtanDown = N3.frac (4586469131) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4586469131 : Int) * (4586469131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21035699089615895161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P04AtanDown ^ 2) = (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) := pow_two q11EdgeS003G032082P04AtanDown
  have hBridge8 : (q11EdgeS003G032082P04AtanDown ^ 2) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P04AtanDown ^ 2)) = N3.frac (-21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P04AtanH4 = N3.frac (207594803954457846346175) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1093eaea114c09a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21035699089615895161 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-21035699089615895161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P04AtanDown ^ 2)) * q11EdgeS003G032082P04AtanH5) = N3.frac (-21035699089615895161) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-21035699089615895161 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207594803954457846346175 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082P04AtanDown ^ 2)) * q11EdgeS003G032082P04AtanH5)) = N3.frac (207594803954457846346175) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207594803954457846346175 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207594803954457846346175 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082P04AtanDown ^ 2)) * q11EdgeS003G032082P04AtanH5)) = q11EdgeS003G032082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P04AtanDown ^ 2) 4 1 q11EdgeS003G032082P04AtanH5 q11EdgeS003G032082P04AtanH4 q11EdgeS003G032082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7b5d96c43c8c2a44 : q11EdgeS003G032082P04AtanH3 = N3.frac (35293812081672630602135035736128460965479464719) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G032082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P04AtanH3_exact : hsum (-q11EdgeS003G032082P04AtanDown ^ 2) 3 3 = q11EdgeS003G032082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G032082P04AtanDown = N3.frac (4586469131) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4586469131 : Int) * (4586469131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21035699089615895161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P04AtanDown ^ 2) = (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) := pow_two q11EdgeS003G032082P04AtanDown
  have hBridge8 : (q11EdgeS003G032082P04AtanDown ^ 2) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P04AtanDown ^ 2)) = N3.frac (-21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P04AtanH3 = N3.frac (35293812081672630602135035736128460965479464719) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7b5d96c43c8c2a44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P04AtanH4 = N3.frac (207594803954457846346175) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1093eaea114c09a3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-21035699089615895161 : Int) * (207594803954457846346175 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-4366901828553779151077429678077665713359175 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P04AtanDown ^ 2)) * q11EdgeS003G032082P04AtanH4) = N3.frac (-4366901828553779151077429678077665713359175) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-4366901828553779151077429678077665713359175 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35293812081672630602135035736128460965479464719 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082P04AtanDown ^ 2)) * q11EdgeS003G032082P04AtanH4)) = N3.frac (35293812081672630602135035736128460965479464719) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35293812081672630602135035736128460965479464719 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35293812081672630602135035736128460965479464719 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082P04AtanDown ^ 2)) * q11EdgeS003G032082P04AtanH4)) = q11EdgeS003G032082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P04AtanDown ^ 2) 3 2 q11EdgeS003G032082P04AtanH4 q11EdgeS003G032082P04AtanH3 q11EdgeS003G032082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9bf6ef4193a7196f : q11EdgeS003G032082P04AtanH2 = N3.frac (4667098610030470767239920808812833737230150511063050721694418964052877) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G032082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P04AtanH2_exact : hsum (-q11EdgeS003G032082P04AtanDown ^ 2) 2 4 = q11EdgeS003G032082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G032082P04AtanDown = N3.frac (4586469131) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4586469131 : Int) * (4586469131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21035699089615895161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P04AtanDown ^ 2) = (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) := pow_two q11EdgeS003G032082P04AtanDown
  have hBridge8 : (q11EdgeS003G032082P04AtanDown ^ 2) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P04AtanDown ^ 2)) = N3.frac (-21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P04AtanH2 = N3.frac (4667098610030470767239920808812833737230150511063050721694418964052877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9bf6ef4193a7196f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P04AtanH3 = N3.frac (35293812081672630602135035736128460965479464719) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7b5d96c43c8c2a44
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-21035699089615895161 : Int) * (35293812081672630602135035736128460965479464719 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-742430010675515437227911002663455395496952028420692131356302324759 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P04AtanDown ^ 2)) * q11EdgeS003G032082P04AtanH3) = N3.frac (-742430010675515437227911002663455395496952028420692131356302324759) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-742430010675515437227911002663455395496952028420692131356302324759 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4667098610030470767239920808812833737230150511063050721694418964052877 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082P04AtanDown ^ 2)) * q11EdgeS003G032082P04AtanH3)) = N3.frac (4667098610030470767239920808812833737230150511063050721694418964052877) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4667098610030470767239920808812833737230150511063050721694418964052877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4667098610030470767239920808812833737230150511063050721694418964052877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082P04AtanDown ^ 2)) * q11EdgeS003G032082P04AtanH3)) = q11EdgeS003G032082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P04AtanDown ^ 2) 2 3 q11EdgeS003G032082P04AtanH3 q11EdgeS003G032082P04AtanH2 q11EdgeS003G032082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cc7feba08911ddf7 : q11EdgeS003G032082P04AtanH1 = N3.frac (146950358859663548768872925605841514706532942894817413597065415196325499497848472624721569883) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G032082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P04AtanH1_exact : hsum (-q11EdgeS003G032082P04AtanDown ^ 2) 1 5 = q11EdgeS003G032082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G032082P04AtanDown = N3.frac (4586469131) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4586469131 : Int) * (4586469131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21035699089615895161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P04AtanDown ^ 2) = (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) := pow_two q11EdgeS003G032082P04AtanDown
  have hBridge8 : (q11EdgeS003G032082P04AtanDown ^ 2) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P04AtanDown ^ 2)) = N3.frac (-21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P04AtanH1 = N3.frac (146950358859663548768872925605841514706532942894817413597065415196325499497848472624721569883) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cc7feba08911ddf7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P04AtanH2 = N3.frac (4667098610030470767239920808812833737230150511063050721694418964052877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9bf6ef4193a7196f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-21035699089615895161 : Int) * (4667098610030470767239920808812833737230150511063050721694418964052877 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-98175681982165583630497526210471294369931772942359495730973491443900578817395852892428197 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P04AtanDown ^ 2)) * q11EdgeS003G032082P04AtanH2) = N3.frac (-98175681982165583630497526210471294369931772942359495730973491443900578817395852892428197) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-98175681982165583630497526210471294369931772942359495730973491443900578817395852892428197 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146950358859663548768872925605841514706532942894817413597065415196325499497848472624721569883 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082P04AtanDown ^ 2)) * q11EdgeS003G032082P04AtanH2)) = N3.frac (146950358859663548768872925605841514706532942894817413597065415196325499497848472624721569883) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146950358859663548768872925605841514706532942894817413597065415196325499497848472624721569883 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146950358859663548768872925605841514706532942894817413597065415196325499497848472624721569883 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082P04AtanDown ^ 2)) * q11EdgeS003G032082P04AtanH2)) = q11EdgeS003G032082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P04AtanDown ^ 2) 1 4 q11EdgeS003G032082P04AtanH2 q11EdgeS003G032082P04AtanH1 q11EdgeS003G032082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1c1d34c0a57d5f1c : q11EdgeS003G032082P04AtanH0 = N3.frac (8329913646964721152261726706773555665587006646823102568784140401007191055291694860946984708338233641429340141407997) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G032082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P04AtanH0_exact : hsum (-q11EdgeS003G032082P04AtanDown ^ 2) 0 6 = q11EdgeS003G032082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G032082P04AtanDown = N3.frac (4586469131) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4586469131 : Int) * (4586469131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21035699089615895161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P04AtanDown ^ 2) = (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) := pow_two q11EdgeS003G032082P04AtanDown
  have hBridge8 : (q11EdgeS003G032082P04AtanDown ^ 2) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P04AtanDown ^ 2)) = N3.frac (-21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P04AtanH0 = N3.frac (8329913646964721152261726706773555665587006646823102568784140401007191055291694860946984708338233641429340141407997) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1c1d34c0a57d5f1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P04AtanH1 = N3.frac (146950358859663548768872925605841514706532942894817413597065415196325499497848472624721569883) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cc7feba08911ddf7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-21035699089615895161 : Int) * (146950358859663548768872925605841514706532942894817413597065415196325499497848472624721569883 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-3091203530082953606612767530498401466295145911441663664641132544531719258954233813173529770667279920450263036163 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P04AtanDown ^ 2)) * q11EdgeS003G032082P04AtanH1) = N3.frac (-3091203530082953606612767530498401466295145911441663664641132544531719258954233813173529770667279920450263036163) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-3091203530082953606612767530498401466295145911441663664641132544531719258954233813173529770667279920450263036163 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8329913646964721152261726706773555665587006646823102568784140401007191055291694860946984708338233641429340141407997 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082P04AtanDown ^ 2)) * q11EdgeS003G032082P04AtanH1)) = N3.frac (8329913646964721152261726706773555665587006646823102568784140401007191055291694860946984708338233641429340141407997) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8329913646964721152261726706773555665587006646823102568784140401007191055291694860946984708338233641429340141407997 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8329913646964721152261726706773555665587006646823102568784140401007191055291694860946984708338233641429340141407997 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082P04AtanDown ^ 2)) * q11EdgeS003G032082P04AtanH1)) = q11EdgeS003G032082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P04AtanDown ^ 2) 0 5 q11EdgeS003G032082P04AtanH1 q11EdgeS003G032082P04AtanH0 q11EdgeS003G032082P04AtanH1_exact hBridge33
theorem q11EdgeS003G032082P04AtanP0_exact : (q11EdgeS003G032082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G032082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G032082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_60851d97d4344ef5 : q11EdgeS003G032082P04AtanP1 = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G032082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P04AtanP1_exact : (q11EdgeS003G032082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G032082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G032082P04AtanP1 = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_60851d97d4344ef5
  have hBridge2 : q11EdgeS003G032082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082P04AtanDown = N3.frac (4586469131) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4586469131 : Int) * (4586469131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21035699089615895161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P04AtanDown ^ 2) = (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) := pow_two q11EdgeS003G032082P04AtanDown
  have hBridge10 : (q11EdgeS003G032082P04AtanDown ^ 2) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (21035699089615895161 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21035699089615895161 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P04AtanP0 * (q11EdgeS003G032082P04AtanDown ^ 2)) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21035699089615895161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (21035699089615895161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P04AtanP0 * (q11EdgeS003G032082P04AtanDown ^ 2)) = q11EdgeS003G032082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P04AtanDown ^ 2) 0 q11EdgeS003G032082P04AtanP0 q11EdgeS003G032082P04AtanP1 q11EdgeS003G032082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7309af169267300b : q11EdgeS003G032082P04AtanP2 = N3.frac (442500636188867000475713743507343215921) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G032082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P04AtanP2_exact : (q11EdgeS003G032082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G032082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G032082P04AtanP2 = N3.frac (442500636188867000475713743507343215921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7309af169267300b
  have hBridge2 : q11EdgeS003G032082P04AtanP1 = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_60851d97d4344ef5
  have hBridge3 : q11EdgeS003G032082P04AtanDown = N3.frac (4586469131) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4586469131 : Int) * (4586469131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21035699089615895161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P04AtanDown ^ 2) = (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) := pow_two q11EdgeS003G032082P04AtanDown
  have hBridge10 : (q11EdgeS003G032082P04AtanDown ^ 2) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21035699089615895161 : Int) * (21035699089615895161 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (442500636188867000475713743507343215921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P04AtanP1 * (q11EdgeS003G032082P04AtanDown ^ 2)) = N3.frac (442500636188867000475713743507343215921) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (442500636188867000475713743507343215921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (442500636188867000475713743507343215921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P04AtanP1 * (q11EdgeS003G032082P04AtanDown ^ 2)) = q11EdgeS003G032082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P04AtanDown ^ 2) 1 q11EdgeS003G032082P04AtanP1 q11EdgeS003G032082P04AtanP2 q11EdgeS003G032082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_421e7d6755a32457 : q11EdgeS003G032082P04AtanP3 = N3.frac (9308310229832603994417278828587776144607077850620922058281) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G032082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P04AtanP3_exact : (q11EdgeS003G032082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G032082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G032082P04AtanP3 = N3.frac (9308310229832603994417278828587776144607077850620922058281) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_421e7d6755a32457
  have hBridge2 : q11EdgeS003G032082P04AtanP2 = N3.frac (442500636188867000475713743507343215921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7309af169267300b
  have hBridge3 : q11EdgeS003G032082P04AtanDown = N3.frac (4586469131) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4586469131 : Int) * (4586469131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21035699089615895161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P04AtanDown ^ 2) = (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) := pow_two q11EdgeS003G032082P04AtanDown
  have hBridge10 : (q11EdgeS003G032082P04AtanDown ^ 2) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (442500636188867000475713743507343215921 : Int) * (21035699089615895161 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (9308310229832603994417278828587776144607077850620922058281 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P04AtanP2 * (q11EdgeS003G032082P04AtanDown ^ 2)) = N3.frac (9308310229832603994417278828587776144607077850620922058281) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9308310229832603994417278828587776144607077850620922058281 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (9308310229832603994417278828587776144607077850620922058281 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P04AtanP2 * (q11EdgeS003G032082P04AtanDown ^ 2)) = q11EdgeS003G032082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P04AtanDown ^ 2) 2 q11EdgeS003G032082P04AtanP2 q11EdgeS003G032082P04AtanP3 q11EdgeS003G032082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d086e80a9f31308f : q11EdgeS003G032082P04AtanP4 = N3.frac (195806813027552031695502011980573742846961999596473343720269343347062427878241) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G032082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P04AtanP4_exact : (q11EdgeS003G032082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G032082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G032082P04AtanP4 = N3.frac (195806813027552031695502011980573742846961999596473343720269343347062427878241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d086e80a9f31308f
  have hBridge2 : q11EdgeS003G032082P04AtanP3 = N3.frac (9308310229832603994417278828587776144607077850620922058281) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_421e7d6755a32457
  have hBridge3 : q11EdgeS003G032082P04AtanDown = N3.frac (4586469131) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4586469131 : Int) * (4586469131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21035699089615895161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P04AtanDown ^ 2) = (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) := pow_two q11EdgeS003G032082P04AtanDown
  have hBridge10 : (q11EdgeS003G032082P04AtanDown ^ 2) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9308310229832603994417278828587776144607077850620922058281 : Int) * (21035699089615895161 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (195806813027552031695502011980573742846961999596473343720269343347062427878241 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P04AtanP3 * (q11EdgeS003G032082P04AtanDown ^ 2)) = N3.frac (195806813027552031695502011980573742846961999596473343720269343347062427878241) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (195806813027552031695502011980573742846961999596473343720269343347062427878241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (195806813027552031695502011980573742846961999596473343720269343347062427878241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P04AtanP3 * (q11EdgeS003G032082P04AtanDown ^ 2)) = q11EdgeS003G032082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P04AtanDown ^ 2) 3 q11EdgeS003G032082P04AtanP3 q11EdgeS003G032082P04AtanP4 q11EdgeS003G032082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_188455a60eff493a : q11EdgeS003G032082P04AtanP5 = N3.frac (4118933198544266073671671854814400482747758195552254943211605581743232951128545699517569129091801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G032082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P04AtanP5_exact : (q11EdgeS003G032082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G032082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G032082P04AtanP5 = N3.frac (4118933198544266073671671854814400482747758195552254943211605581743232951128545699517569129091801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_188455a60eff493a
  have hBridge2 : q11EdgeS003G032082P04AtanP4 = N3.frac (195806813027552031695502011980573742846961999596473343720269343347062427878241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d086e80a9f31308f
  have hBridge3 : q11EdgeS003G032082P04AtanDown = N3.frac (4586469131) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4586469131 : Int) * (4586469131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21035699089615895161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P04AtanDown ^ 2) = (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) := pow_two q11EdgeS003G032082P04AtanDown
  have hBridge10 : (q11EdgeS003G032082P04AtanDown ^ 2) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (195806813027552031695502011980573742846961999596473343720269343347062427878241 : Int) * (21035699089615895161 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (4118933198544266073671671854814400482747758195552254943211605581743232951128545699517569129091801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P04AtanP4 * (q11EdgeS003G032082P04AtanDown ^ 2)) = N3.frac (4118933198544266073671671854814400482747758195552254943211605581743232951128545699517569129091801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4118933198544266073671671854814400482747758195552254943211605581743232951128545699517569129091801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (4118933198544266073671671854814400482747758195552254943211605581743232951128545699517569129091801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P04AtanP4 * (q11EdgeS003G032082P04AtanDown ^ 2)) = q11EdgeS003G032082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P04AtanDown ^ 2) 4 q11EdgeS003G032082P04AtanP4 q11EdgeS003G032082P04AtanP5 q11EdgeS003G032082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_88e9b17af9ea9bae : q11EdgeS003G032082P04AtanP6 = N3.frac (86644639334806304997574460240497076697178261101411261417050843812265798098805777412332417453631152554159913560674961) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G032082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P04AtanP6_exact : (q11EdgeS003G032082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G032082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G032082P04AtanP6 = N3.frac (86644639334806304997574460240497076697178261101411261417050843812265798098805777412332417453631152554159913560674961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_88e9b17af9ea9bae
  have hBridge2 : q11EdgeS003G032082P04AtanP5 = N3.frac (4118933198544266073671671854814400482747758195552254943211605581743232951128545699517569129091801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_188455a60eff493a
  have hBridge3 : q11EdgeS003G032082P04AtanDown = N3.frac (4586469131) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4586469131 : Int) * (4586469131 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21035699089615895161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P04AtanDown ^ 2) = (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanDown) := pow_two q11EdgeS003G032082P04AtanDown
  have hBridge10 : (q11EdgeS003G032082P04AtanDown ^ 2) = N3.frac (21035699089615895161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4118933198544266073671671854814400482747758195552254943211605581743232951128545699517569129091801 : Int) * (21035699089615895161 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (86644639334806304997574460240497076697178261101411261417050843812265798098805777412332417453631152554159913560674961 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P04AtanP5 * (q11EdgeS003G032082P04AtanDown ^ 2)) = N3.frac (86644639334806304997574460240497076697178261101411261417050843812265798098805777412332417453631152554159913560674961) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86644639334806304997574460240497076697178261101411261417050843812265798098805777412332417453631152554159913560674961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (86644639334806304997574460240497076697178261101411261417050843812265798098805777412332417453631152554159913560674961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P04AtanP5 * (q11EdgeS003G032082P04AtanDown ^ 2)) = q11EdgeS003G032082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P04AtanDown ^ 2) 5 q11EdgeS003G032082P04AtanP5 q11EdgeS003G032082P04AtanP6 q11EdgeS003G032082P04AtanP5_exact hBridge19
def q11EdgeS003G032082P04AtanSeries : QI := ⟨((9381710028334573912446290737780993934202383367671685438670585146446741166858829969241386747061866394914689446439519958126414954188604856244815173229 : Rat) / (45045 * 2 ^ 481)), ((9381710028590358683449408447809921549791556390319991062663805415636974296810192747031524505019100519660722968596969379696391417164334421655583287699 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS003G032082P04AtanShifted : QI := ⟨((7465276658233138157663396554825602436321533145998022093304459721839590609551645347441777386042600509319095163418972485468000082240951189051959297280174515561162973 : Rat) / (4295825958251953125 * 2 ^ 481)), ((7465276658257531694380391256575867853023756848572984549908749986211043668930571212498333824284347363546095426233249123969506323030859084209207787683149041322432291 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS003G032082P04AtanPositive : QI := ⟨((34665015361135444904762918589292263629195844634241932845331481297526726966021425791253643980392601201859153867452694532650112264579256444681654858499600670381304029 : Rat) / (4295825958251953125 * 2 ^ 481)), ((34665015361159838441614018175618357474226185752451082214703606800675668376736307014096688827652994622818865148268999632456182413099613788737529155772533635789887267 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS003G032082P04AtanValue : QI := ⟨((710536897801 : Rat) / 549755813888), ((355268448901 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_3a6e2ff322222451 : q11EdgeS003G032082P04AtanSeries.lo = N3.frac (9381710028334573912446290737780993934202383367671685438670585146446741166858829969241386747061866394914689446439519958126414954188604856244815173229) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G032082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93f3fdbcfcaae2f8 : q11EdgeS003G032082P04AtanSeries.hi = N3.frac (9381710028590358683449408447809921549791556390319991062663805415636974296810192747031524505019100519660722968596969379696391417164334421655583287699) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G032082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P04AtanSeries_exact : atser q11EdgeS003G032082P04AtanRatio = q11EdgeS003G032082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G032082P04AtanRatio q11EdgeS003G032082P04AtanDown q11EdgeS003G032082P04AtanUp q11EdgeS003G032082P04AtanH0 q11EdgeS003G032082P04AtanP6 q11EdgeS003G032082P04AtanSeries
    q11EdgeS003G032082P04AtanDown_exact q11EdgeS003G032082P04AtanUp_exact q11EdgeS003G032082P04AtanH0_exact q11EdgeS003G032082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P04AtanDown = N3.frac (4586469131) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G032082P04AtanUp = N3.frac (36691753049) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G032082P04AtanH0 = N3.frac (8329913646964721152261726706773555665587006646823102568784140401007191055291694860946984708338233641429340141407997) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1c1d34c0a57d5f1c
  have hBridge7 : q11EdgeS003G032082P04AtanP6 = N3.frac (86644639334806304997574460240497076697178261101411261417050843812265798098805777412332417453631152554159913560674961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_88e9b17af9ea9bae
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4586469131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4586469131 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G032082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4586469131 : Int) * (8329913646964721152261726706773555665587006646823102568784140401007191055291694860946984708338233641429340141407997 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (38204891805699325410871160373375201667324964980345979149375264151589443084114672680404682792322346903481391276266953117040607 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanH0) = N3.frac (38204891805699325410871160373375201667324964980345979149375264151589443084114672680404682792322346903481391276266953117040607) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4586469131 : Int) * (86644639334806304997574460240497076697178261101411261417050843812265798098805777412332417453631152554159913560674961 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (397392963675717491735546291767026678367347529345880811025075012202459442147251186066119691361684905049606249183664004151128891 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanP6) = N3.frac (397392963675717491735546291767026678367347529345880811025075012202459442147251186066119691361684905049606249183664004151128891) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (397392963675717491735546291767026678367347529345880811025075012202459442147251186066119691361684905049606249183664004151128891 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (397392963675717491735546291767026678367347529345880811025075012202459442147251186066119691361684905049606249183664004151128891 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanP6) / (13 : Rat)) = N3.frac (397392963675717491735546291767026678367347529345880811025075012202459442147251186066119691361684905049606249183664004151128891) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((38204891805699325410871160373375201667324964980345979149375264151589443084114672680404682792322346903481391276266953117040607 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (397392963675717491735546291767026678367347529345880811025075012202459442147251186066119691361684905049606249183664004151128891 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (9381710028334573912446290737780993934202383367671685438670585146446741166858829969241386747061866394914689446439519958126414954188604856244815173229 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanH0) - ((q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanP6) / (13 : Rat))) = N3.frac (9381710028334573912446290737780993934202383367671685438670585146446741166858829969241386747061866394914689446439519958126414954188604856244815173229) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((38204891805699325410871160373375201667324964980345979149375264151589443084114672680404682792322346903481391276266953117040607 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (397392963675717491735546291767026678367347529345880811025075012202459442147251186066119691361684905049606249183664004151128891 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (9381710028334573915200223976053716151929719169617180319756303524813695187262599803804430681142317114352898907575996350120186261031396405012138387859 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanH0) + ((q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanP6) / (13 : Rat))) = N3.frac (9381710028334573915200223976053716151929719169617180319756303524813695187262599803804430681142317114352898907575996350120186261031396405012138387859) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36691753049 : Int) * 137438953472 - (4586469131 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G032082P04AtanUp - q11EdgeS003G032082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9381710028334573915200223976053716151929719169617180319756303524813695187262599803804430681142317114352898907575996350120186261031396405012138387859 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (9381710028590358683449408447809921549791556390319991062663805415636974296810192747031524505019100519660722968596969379696391417164334421655583287699 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanH0) + ((q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G032082P04AtanUp - q11EdgeS003G032082P04AtanDown)) = N3.frac (9381710028590358683449408447809921549791556390319991062663805415636974296810192747031524505019100519660722968596969379696391417164334421655583287699) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G032082P04AtanSeries.lo = N3.frac (9381710028334573912446290737780993934202383367671685438670585146446741166858829969241386747061866394914689446439519958126414954188604856244815173229) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3a6e2ff322222451
  have hBridge52 : q11EdgeS003G032082P04AtanSeries.hi = N3.frac (9381710028590358683449408447809921549791556390319991062663805415636974296810192747031524505019100519660722968596969379696391417164334421655583287699) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_93f3fdbcfcaae2f8
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9381710028334573912446290737780993934202383367671685438670585146446741166858829969241386747061866394914689446439519958126414954188604856244815173229 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (9381710028334573912446290737780993934202383367671685438670585146446741166858829969241386747061866394914689446439519958126414954188604856244815173229 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanH0) - ((q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanP6) / (13 : Rat))) = q11EdgeS003G032082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9381710028590358683449408447809921549791556390319991062663805415636974296810192747031524505019100519660722968596969379696391417164334421655583287699 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (9381710028590358683449408447809921549791556390319991062663805415636974296810192747031524505019100519660722968596969379696391417164334421655583287699 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanH0) + ((q11EdgeS003G032082P04AtanDown * q11EdgeS003G032082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G032082P04AtanUp - q11EdgeS003G032082P04AtanDown)) = q11EdgeS003G032082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e637695c85f3fa12 : q11EdgeS003G032082P04AtanShifted.lo = N3.frac (7465276658233138157663396554825602436321533145998022093304459721839590609551645347441777386042600509319095163418972485468000082240951189051959297280174515561162973) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G032082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44b7753368bcdb4e : q11EdgeS003G032082P04AtanShifted.hi = N3.frac (7465276658257531694380391256575867853023756848572984549908749986211043668930571212498333824284347363546095426233249123969506323030859084209207787683149041322432291) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G032082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P04AtanShifted_exact : atanS q11EdgeS003G032082P04AtanReduced = q11EdgeS003G032082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G032082P04AtanReduced q11EdgeS003G032082P04AtanRatio q11EdgeS003G032082P04AtanIndex q11EdgeS003G032082P04AtanSeries q11EdgeS003G032082P04AtanShifted
    q11EdgeS003G032082P04AtanIndex_exact q11EdgeS003G032082P04AtanRatio_exact q11EdgeS003G032082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G032082P04AtanSeries.lo = N3.frac (9381710028334573912446290737780993934202383367671685438670585146446741166858829969241386747061866394914689446439519958126414954188604856244815173229) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3a6e2ff322222451
  have hBridge9 : q11EdgeS003G032082P04AtanSeries.hi = N3.frac (9381710028590358683449408447809921549791556390319991062663805415636974296810192747031524505019100519660722968596969379696391417164334421655583287699) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_93f3fdbcfcaae2f8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (9381710028334573912446290737780993934202383367671685438670585146446741166858829969241386747061866394914689446439519958126414954188604856244815173229 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (7465276658233138157663396554825602436321533145998022093304459721839590609551645347441777386042600509319095163418972485468000082240951189051959297280174515561162973 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G032082P04AtanSeries.lo) = N3.frac (7465276658233138157663396554825602436321533145998022093304459721839590609551645347441777386042600509319095163418972485468000082240951189051959297280174515561162973) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (9381710028590358683449408447809921549791556390319991062663805415636974296810192747031524505019100519660722968596969379696391417164334421655583287699 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (7465276658257531694380391256575867853023756848572984549908749986211043668930571212498333824284347363546095426233249123969506323030859084209207787683149041322432291 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G032082P04AtanSeries.hi) = N3.frac (7465276658257531694380391256575867853023756848572984549908749986211043668930571212498333824284347363546095426233249123969506323030859084209207787683149041322432291) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G032082P04AtanShifted.lo = N3.frac (7465276658233138157663396554825602436321533145998022093304459721839590609551645347441777386042600509319095163418972485468000082240951189051959297280174515561162973) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e637695c85f3fa12
  have hBridge21 : q11EdgeS003G032082P04AtanShifted.hi = N3.frac (7465276658257531694380391256575867853023756848572984549908749986211043668930571212498333824284347363546095426233249123969506323030859084209207787683149041322432291) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_44b7753368bcdb4e
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7465276658233138157663396554825602436321533145998022093304459721839590609551645347441777386042600509319095163418972485468000082240951189051959297280174515561162973 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (7465276658233138157663396554825602436321533145998022093304459721839590609551645347441777386042600509319095163418972485468000082240951189051959297280174515561162973 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G032082P04AtanSeries.lo) = q11EdgeS003G032082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (7465276658257531694380391256575867853023756848572984549908749986211043668930571212498333824284347363546095426233249123969506323030859084209207787683149041322432291 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (7465276658257531694380391256575867853023756848572984549908749986211043668930571212498333824284347363546095426233249123969506323030859084209207787683149041322432291 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G032082P04AtanSeries.hi) = q11EdgeS003G032082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G032082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a11af6be75f959d6 : q11EdgeS003G032082P04AtanPositive.lo = N3.frac (34665015361135444904762918589292263629195844634241932845331481297526726966021425791253643980392601201859153867452694532650112264579256444681654858499600670381304029) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G032082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bebf1dafa22c42ea : q11EdgeS003G032082P04AtanPositive.hi = N3.frac (34665015361159838441614018175618357474226185752451082214703606800675668376736307014096688827652994622818865148268999632456182413099613788737529155772533635789887267) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G032082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P04AtanPositive_exact : atanP q11EdgeS003G032082P04AtanMagnitude = q11EdgeS003G032082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G032082P04AtanMagnitude q11EdgeS003G032082P04AtanReduced q11EdgeS003G032082P04AtanShifted q11EdgeS003G032082P04AtanPositive
    q11EdgeS003G032082P04AtanReduced_exact q11EdgeS003G032082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P04AtanMagnitude = N3.frac (2024538156601403364931) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (1 : Int) * 578521766825000000000 < (2024538156601403364931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1446016389776403364930 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G032082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G032082P04AtanShifted.lo = N3.frac (7465276658233138157663396554825602436321533145998022093304459721839590609551645347441777386042600509319095163418972485468000082240951189051959297280174515561162973) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e637695c85f3fa12
  have hBridge24 : q11EdgeS003G032082P04AtanShifted.hi = N3.frac (7465276658257531694380391256575867853023756848572984549908749986211043668930571212498333824284347363546095426233249123969506323030859084209207787683149041322432291) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_44b7753368bcdb4e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (7465276658257531694380391256575867853023756848572984549908749986211043668930571212498333824284347363546095426233249123969506323030859084209207787683149041322432291 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (34665015361135444904762918589292263629195844634241932845331481297526726966021425791253643980392601201859153867452694532650112264579256444681654858499600670381304029 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082P04AtanShifted.hi) = N3.frac (34665015361135444904762918589292263629195844634241932845331481297526726966021425791253643980392601201859153867452694532650112264579256444681654858499600670381304029) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (7465276658233138157663396554825602436321533145998022093304459721839590609551645347441777386042600509319095163418972485468000082240951189051959297280174515561162973 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (34665015361159838441614018175618357474226185752451082214703606800675668376736307014096688827652994622818865148268999632456182413099613788737529155772533635789887267 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082P04AtanShifted.lo) = N3.frac (34665015361159838441614018175618357474226185752451082214703606800675668376736307014096688827652994622818865148268999632456182413099613788737529155772533635789887267) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G032082P04AtanPositive.lo = N3.frac (34665015361135444904762918589292263629195844634241932845331481297526726966021425791253643980392601201859153867452694532650112264579256444681654858499600670381304029) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a11af6be75f959d6
  have hBridge46 : q11EdgeS003G032082P04AtanPositive.hi = N3.frac (34665015361159838441614018175618357474226185752451082214703606800675668376736307014096688827652994622818865148268999632456182413099613788737529155772533635789887267) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bebf1dafa22c42ea
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (34665015361135444904762918589292263629195844634241932845331481297526726966021425791253643980392601201859153867452694532650112264579256444681654858499600670381304029 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (34665015361135444904762918589292263629195844634241932845331481297526726966021425791253643980392601201859153867452694532650112264579256444681654858499600670381304029 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082P04AtanShifted.hi) = q11EdgeS003G032082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (34665015361159838441614018175618357474226185752451082214703606800675668376736307014096688827652994622818865148268999632456182413099613788737529155772533635789887267 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (34665015361159838441614018175618357474226185752451082214703606800675668376736307014096688827652994622818865148268999632456182413099613788737529155772533635789887267 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082P04AtanShifted.lo) = q11EdgeS003G032082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G032082P04AtanValue_exact : atanI q11EdgeS003G032082P04AtanArgument = q11EdgeS003G032082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G032082P04AtanArgument q11EdgeS003G032082P04AtanMagnitude q11EdgeS003G032082P04AtanPositive q11EdgeS003G032082P04AtanValue
    q11EdgeS003G032082P04AtanMagnitude_exact q11EdgeS003G032082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P04AtanArgument = N3.frac (2024538156601403364931) (578521766825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (578521766825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578521766824999999999 rfl
  have hInt7 : (0 : Int) * 578521766825000000000 ≤ (2024538156601403364931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2024538156601403364931 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G032082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082P04AtanPositive.lo = N3.frac (34665015361135444904762918589292263629195844634241932845331481297526726966021425791253643980392601201859153867452694532650112264579256444681654858499600670381304029) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a11af6be75f959d6
  have hBridge10 : q11EdgeS003G032082P04AtanPositive.hi = N3.frac (34665015361159838441614018175618357474226185752451082214703606800675668376736307014096688827652994622818865148268999632456182413099613788737529155772533635789887267) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bebf1dafa22c42ea
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1421073795602 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (34665015361135444904762918589292263629195844634241932845331481297526726966021425791253643980392601201859153867452694532650112264579256444681654858499600670381304029 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13955429291434934598703971120424773591873781501418694846310426254466798273756843863465566741288849511536341119557736976350429735297927912438914136928423523337109504 rfl
  have hInt13 : (34665015361135444904762918589292263629195844634241932845331481297526726966021425791253643980392601201859153867452694532650112264579256444681654858499600670381304029 : Int) * 1099511627776 < ((1421073795602 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12865547623730751066919512006412608961693266254078975420880645302830883529972469483076636859116842749376440426532152803374731638693760017023869863071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS003G032082P04AtanPositive.lo) = N3.frac (1421073795602) 1099511627776 := root129_rdn_cert (1421073795602 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1421073795604 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (34665015361159838441614018175618357474226185752451082214703606800675668376736307014096688827652994622818865148268999632456182413099613788737529155772533635789887267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13955429786635596429964163086632442028992590880590615627374938963541937624681165088367827554456503735949021903090178121885449597376666472378772679050480458705928191 rfl
  have hInt17 : (34665015361159838441614018175618357474226185752451082214703606800675668376736307014096688827652994622818865148268999632456182413099613788737529155772533635789887267 : Int) * 1099511627776 ≤ (1421073795604 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12865547128530089235659320040204940524574456874907054639816132593755744179048148258174376045949188524963759642999711657839711776615021457084011320949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS003G032082P04AtanPositive.hi) = N3.frac (1421073795604) 1099511627776 := root129_rup_cert (1421073795604 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G032082P04AtanValue.lo = N3.frac (710536897801) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G032082P04AtanValue.hi = N3.frac (355268448901) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1421073795602 : Int) * 549755813888 = (710536897801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G032082P04AtanPositive.lo) = q11EdgeS003G032082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1421073795604 : Int) * 274877906944 = (355268448901 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G032082P04AtanPositive.hi) = q11EdgeS003G032082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G032082P04 : EV := ⟨⟨((-31922016319 : Rat) / 137438953472), ((-255376130533 : Rat) / 1099511627776)⟩, ⟨((529316832619 : Rat) / 1099511627776), ((264658416315 : Rat) / 549755813888)⟩, ⟨((710536897801 : Rat) / 549755813888), ((355268448901 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G032082P04AtU_exact : edge q11EdgeS003G032082P04U q11EdgeS003G032082Y = q11EdgeS003G032082P04 := by
  refine q11Edge082_exact q11EdgeS003G032082P04U q11EdgeS003G032082Y q11EdgeS003G032082P04LogArgument q11EdgeS003G032082P04AtanArgument q11EdgeS003G032082P04LogValue q11EdgeS003G032082P04AtanValue q11EdgeS003G032082P04
    q11EdgeS003G032082P04LogArgument_exact q11EdgeS003G032082P04AtanArgument_exact q11EdgeS003G032082P04LogValue_exact q11EdgeS003G032082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P04U = N3.frac (2024538156601403364931) (1301057368805372845000) := rfl
  have hBridge5 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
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
  have hInt17 : 0 < (1301057368805372845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1301057368805372844999 rfl
  have hInt18 : (0 : Int) * 1301057368805372845000 ≤ (2024538156601403364931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2024538156601403364931 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G032082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260211473761074569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260211473761074568 rfl
  have hInt22 : (0 : Int) * 260211473761074569 ≤ (115704353365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115704353365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G032082P04LogValue.lo = N3.frac (529316832619) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G032082P04LogValue.hi = N3.frac (264658416315) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (529316832619 : Int) * (1099511627776 : Int) = (529316832619 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P04LogValue.lo) = N3.frac (529316832619) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (264658416315 : Int) * (549755813888 : Int) = (264658416315 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P04LogValue.hi) = N3.frac (264658416315) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G032082P04AtanValue.lo = N3.frac (710536897801) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G032082P04AtanValue.hi = N3.frac (355268448901) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((529316832619 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-570194795157 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P04LogValue.lo) - (1 : Rat)) = N3.frac (-570194795157) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1430527705405155061340538142720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2024538156601403364931 : Int) * (-570194795157 : Int) * (1430527705405155061340538142720000 : Int) = (-1154381119490867578965562062439167 : Int) * 1301057368805372845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P04LogValue.lo) - (1 : Rat))) = N3.frac (-1154381119490867578965562062439167) (1430527705405155061340538142720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2235199539695554783344590848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (115704353365000000 : Int) * (710536897801 : Int) * (2235199539695554783344590848 : Int) = (1284565817219340553911953125 : Int) * 260211473761074569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G032082Y * q11EdgeS003G032082P04AtanValue.lo) = N3.frac (1284565817219340553911953125) (2235199539695554783344590848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1430527705405155061340538142720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2235199539695554783344590848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1430527705405155061340538142720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1154381119490867578965562062439167 : Int) * 2235199539695554783344590848 + (1284565817219340553911953125 : Int) * 1430527705405155061340538142720000) * (1430527705405155061340538142720000 : Int) = (-332258996470489624461912062439167 : Int) * 1430527705405155061340538142720000 * 2235199539695554783344590848 := rfl
  have hBridge57 : ((q11EdgeS003G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P04AtanValue.lo)) = N3.frac (-332258996470489624461912062439167) (1430527705405155061340538142720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((264658416315 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-285097397573 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P04LogValue.hi) - (1 : Rat)) = N3.frac (-285097397573) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2024538156601403364931 : Int) * (-285097397573 : Int) * (715263852702577530670269071360000 : Int) = (-577190559734298829621473312712463 : Int) * 1301057368805372845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P04LogValue.hi) - (1 : Rat))) = N3.frac (-577190559734298829621473312712463) (715263852702577530670269071360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1117599769847777391672295424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (115704353365000000 : Int) * (355268448901 : Int) * (1117599769847777391672295424 : Int) = (642282908610574217216640625 : Int) * 260211473761074569 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G032082Y * q11EdgeS003G032082P04AtanValue.hi) = N3.frac (642282908610574217216640625) (1117599769847777391672295424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1117599769847777391672295424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (715263852702577530670269071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-577190559734298829621473312712463 : Int) * 1117599769847777391672295424 + (642282908610574217216640625 : Int) * 715263852702577530670269071360000) * (715263852702577530670269071360000 : Int) = (-166129498223531330602823312712463 : Int) * 715263852702577530670269071360000 * 1117599769847777391672295424 := rfl
  have hBridge77 : ((q11EdgeS003G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P04AtanValue.hi)) = N3.frac (-166129498223531330602823312712463) (715263852702577530670269071360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1430527705405155061340538142720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-255376130552 : Int) * 1430527705405155061340538142720000 ≤ (-332258996470489624461912062439167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1311589258868956979340471233937408 rfl
  have hInt80 : (-332258996470489624461912062439167 : Int) * 1099511627776 < ((-255376130552 : Int)+1) * 1430527705405155061340538142720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118938446536198082000066908782591 rfl
  have hBridge81 : (rdn ((q11EdgeS003G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P04AtanValue.lo))) = N3.frac (-255376130552) 1099511627776 := root129_rdn_cert (-255376130552 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (715263852702577530670269071360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-255376130533 : Int)-1) * 715263852702577530670269071360000 < (-166129498223531330602823312712463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 660154532660558978733453934067711 rfl
  have hInt84 : (-166129498223531330602823312712463 : Int) * 1099511627776 ≤ (-255376130533 : Int) * 715263852702577530670269071360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55109320042018551936815137292288 rfl
  have hBridge85 : (rup ((q11EdgeS003G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P04AtanValue.hi))) = N3.frac (-255376130533) 1099511627776 := root129_rup_cert (-255376130533 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G032082P04.g.lo = N3.frac (-31922016319) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-255376130552 : Int) * 137438953472 = (-31922016319 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P04AtanValue.lo))) = q11EdgeS003G032082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G032082P04.g.hi = N3.frac (-255376130533) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-255376130533 : Int) * 1099511627776 = (-255376130533 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P04AtanValue.hi))) = q11EdgeS003G032082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G032082P04.l.lo = N3.frac (529316832619) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (529316832619 : Int) * 1099511627776 = (529316832619 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P04LogValue.lo) = q11EdgeS003G032082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G032082P04.l.hi = N3.frac (264658416315) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (264658416315 : Int) * 549755813888 = (264658416315 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P04LogValue.hi) = q11EdgeS003G032082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G032082P04.a.lo = N3.frac (710536897801) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (710536897801 : Int) * 549755813888 = (710536897801 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G032082P04AtanValue.lo = q11EdgeS003G032082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G032082P04.a.hi = N3.frac (355268448901) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (355268448901 : Int) * 274877906944 = (355268448901 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G032082P04AtanValue.hi = q11EdgeS003G032082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G032082P04_exact : edge (q11EdgeS003G032082X - pinnedEdge 4) q11EdgeS003G032082Y = q11EdgeS003G032082P04 := by
  rw [q11EdgeS003G032082P04U_exact]
  exact q11EdgeS003G032082P04AtU_exact

end Li2Lean.P0.Q11Data
end
