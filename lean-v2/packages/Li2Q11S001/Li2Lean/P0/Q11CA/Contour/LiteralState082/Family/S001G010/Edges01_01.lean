/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G010.Coordinates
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
def q11EdgeS001G010082P01U : Rat := ((317283012788687019287 : Rat) / 156484648155584502500)
def q11EdgeS001G010082P01LogArgument : Rat := ((100860778703125613375179181779812709988369 : Rat) / 24487445108377076240141777418172506250000)
def q11EdgeS001G010082P01AtanArgument : Rat := ((317283012788687019287 : Rat) / 13866091693750000000)
theorem q11EdgeS001G010082P01U_exact : q11EdgeS001G010082X - pinnedEdge 1 = q11EdgeS001G010082P01U := by
  have hBridge1 : q11EdgeS001G010082X = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156484648155584502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751929511694062415449 : Int) * 32 - (12 : Int) * 312969296311169005000) * (156484648155584502500 : Int) = (317283012788687019287 : Int) * 312969296311169005000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G010082X - pinnedEdge 1) = N3.frac (317283012788687019287) (156484648155584502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G010082P01U = N3.frac (317283012788687019287) (156484648155584502500) := rfl
  have hInt9 : (156484648155584502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156484648155584502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (317283012788687019287 : Int) * 156484648155584502500 = (317283012788687019287 : Int) * 156484648155584502500 := rfl
  have hBridge12 : (q11EdgeS001G010082X - pinnedEdge 1) = q11EdgeS001G010082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G010082P01LogArgument_exact : q11EdgeS001G010082P01U ^ 2 + q11EdgeS001G010082Y ^ 2 = q11EdgeS001G010082P01LogArgument := by
  have hBridge1 : q11EdgeS001G010082P01U = N3.frac (317283012788687019287) (156484648155584502500) := rfl
  have hInt2 : (156484648155584502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156484648155584502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317283012788687019287 : Int) * (317283012788687019287 : Int) * (24487445108377076240141777418172506250000 : Int) = (100668510204266130631390119279812709988369 : Int) * 156484648155584502500 * 156484648155584502500 := rfl
  have hBridge6 : (q11EdgeS001G010082P01U * q11EdgeS001G010082P01U) = N3.frac (100668510204266130631390119279812709988369) (24487445108377076240141777418172506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P01U ^ 2) = (q11EdgeS001G010082P01U * q11EdgeS001G010082P01U) := pow_two q11EdgeS001G010082P01U
  have hBridge8 : (q11EdgeS001G010082P01U ^ 2) = N3.frac (100668510204266130631390119279812709988369) (24487445108377076240141777418172506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt10 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5546436677500000 : Int) * (5546436677500000 : Int) * (3917991217340332198422684386907601 : Int) = (30762959817517239006250000000000 : Int) * 62593859262233801 * 62593859262233801 := rfl
  have hBridge14 : (q11EdgeS001G010082Y * q11EdgeS001G010082Y) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G010082Y ^ 2) = (q11EdgeS001G010082Y * q11EdgeS001G010082Y) := pow_two q11EdgeS001G010082Y
  have hBridge16 : (q11EdgeS001G010082Y ^ 2) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := hBridge15.trans hBridge14
  have hInt17 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((100668510204266130631390119279812709988369 : Int) * 3917991217340332198422684386907601 + (30762959817517239006250000000000 : Int) * 24487445108377076240141777418172506250000) * (24487445108377076240141777418172506250000 : Int) = (100860778703125613375179181779812709988369 : Int) * 24487445108377076240141777418172506250000 * 3917991217340332198422684386907601 := rfl
  have hBridge21 : ((q11EdgeS001G010082P01U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = N3.frac (100860778703125613375179181779812709988369) (24487445108377076240141777418172506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G010082P01LogArgument = N3.frac (100860778703125613375179181779812709988369) (24487445108377076240141777418172506250000) := rfl
  have hInt23 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100860778703125613375179181779812709988369 : Int) * 24487445108377076240141777418172506250000 = (100860778703125613375179181779812709988369 : Int) * 24487445108377076240141777418172506250000 := rfl
  have hBridge26 : ((q11EdgeS001G010082P01U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = q11EdgeS001G010082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G010082P01AtanArgument_exact : q11EdgeS001G010082P01U / q11EdgeS001G010082Y = q11EdgeS001G010082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G010082P01U = N3.frac (317283012788687019287) (156484648155584502500) := rfl
  have hBridge2 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt3 : (156484648155584502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13866091693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5546436677500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (317283012788687019287 : Int) * 62593859262233801 * (13866091693750000000 : Int) = (317283012788687019287 : Int) * 156484648155584502500 * (5546436677500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G010082P01U / q11EdgeS001G010082Y) = N3.frac (317283012788687019287) (13866091693750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G010082P01AtanArgument = N3.frac (317283012788687019287) (13866091693750000000) := rfl
  have hInt10 : (13866091693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13866091693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317283012788687019287 : Int) * 13866091693750000000 = (317283012788687019287 : Int) * 13866091693750000000 := rfl
  have hBridge13 : (q11EdgeS001G010082P01U / q11EdgeS001G010082Y) = q11EdgeS001G010082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G010082P01LogK : Int := 2
def q11EdgeS001G010082P01LogDown : Rat := ((566094168255 : Rat) / 549755813888)
def q11EdgeS001G010082P01LogUp : Rat := ((1132188336511 : Rat) / 1099511627776)
def q11EdgeS001G010082P01LogY : Rat := ((16338354367 : Rat) / 1115849982143)
theorem q11EdgeS001G010082P01LogK_exact : logRed q11EdgeS001G010082P01LogArgument = q11EdgeS001G010082P01LogK := by
  have hBridge1 : q11EdgeS001G010082P01LogArgument = N3.frac (100860778703125613375179181779812709988369) (24487445108377076240141777418172506250000) := rfl
  have hInt2 : (24487445108377076240141777418172506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3352575308976190250279022374726046058271 : Int) * 100860778703125613375179181779812709988369 + (13808845913799833189671963530097408654433 : Int) * 24487445108377076240141777418172506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G010082P01LogArgument.num = (100860778703125613375179181779812709988369 : Int) ∧ q11EdgeS001G010082P01LogArgument.den = (24487445108377076240141777418172506250000 : Nat) := N3.canonical hInt2 (-3352575308976190250279022374726046058271) (13808845913799833189671963530097408654433) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 100860778703125613375179181779812709988369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (100860778703125613375179181779812709988369 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 100860778703125613375179181779812709988369 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24487445108377076240141777418172506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24487445108377076240141777418172506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24487445108377076240141777418172506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100860778703125613375179181779812709988369 : Int) * 1 * (97949780433508304960567109672690025000000 : Int) = (100860778703125613375179181779812709988369 : Int) * 24487445108377076240141777418172506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G010082P01LogArgument / pow2z (2 : Int)) = N3.frac (100860778703125613375179181779812709988369) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (97949780433508304960567109672690025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97949780433508304960567109672690024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (100860778703125613375179181779812709988369 : Int) * 3 ≤ (4 : Int) * 97949780433508304960567109672690025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89216785624656379716730893351321970034893 rfl
  have hBridge42 : (q11EdgeS001G010082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (97949780433508304960567109672690025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97949780433508304960567109672690024999999 rfl
  have hInt45 : (2 : Int) * 97949780433508304960567109672690025000000 ≤ (100860778703125613375179181779812709988369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106682775242360230204403325994058079965107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G010082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G010082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G010082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 100860778703125613375179181779812709988369 : Int) - (Nat.log2 24487445108377076240141777418172506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G010082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G010082P01LogDown_exact : rdn (q11EdgeS001G010082P01LogArgument / pow2z q11EdgeS001G010082P01LogK) = q11EdgeS001G010082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G010082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G010082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P01LogArgument = N3.frac (100860778703125613375179181779812709988369) (24487445108377076240141777418172506250000) := rfl
  have hInt10 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100860778703125613375179181779812709988369 : Int) * 1 * (97949780433508304960567109672690025000000 : Int) = (100860778703125613375179181779812709988369 : Int) * 24487445108377076240141777418172506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P01LogArgument / pow2z q11EdgeS001G010082P01LogK) = N3.frac (100860778703125613375179181779812709988369) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97949780433508304960567109672690025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1132188336510 : Int) * 97949780433508304960567109672690025000000 ≤ (100860778703125613375179181779812709988369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95042964567442507848023594105100467337344 rfl
  have hInt18 : (100860778703125613375179181779812709988369 : Int) * 1099511627776 < ((1132188336510 : Int)+1) * 97949780433508304960567109672690025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2906815866065797112543515567589557662655 rfl
  have hBridge19 : (rdn (q11EdgeS001G010082P01LogArgument / pow2z q11EdgeS001G010082P01LogK)) = N3.frac (1132188336510) 1099511627776 := root129_rdn_cert (1132188336510 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082P01LogDown = N3.frac (566094168255) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132188336510 : Int) * 549755813888 = (566094168255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G010082P01LogArgument / pow2z q11EdgeS001G010082P01LogK)) = q11EdgeS001G010082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082P01LogUp_exact : rup (q11EdgeS001G010082P01LogArgument / pow2z q11EdgeS001G010082P01LogK) = q11EdgeS001G010082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G010082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G010082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P01LogArgument = N3.frac (100860778703125613375179181779812709988369) (24487445108377076240141777418172506250000) := rfl
  have hInt10 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100860778703125613375179181779812709988369 : Int) * 1 * (97949780433508304960567109672690025000000 : Int) = (100860778703125613375179181779812709988369 : Int) * 24487445108377076240141777418172506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P01LogArgument / pow2z q11EdgeS001G010082P01LogK) = N3.frac (100860778703125613375179181779812709988369) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97949780433508304960567109672690025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1132188336511 : Int)-1) * 97949780433508304960567109672690025000000 < (100860778703125613375179181779812709988369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95042964567442507848023594105100467337343 rfl
  have hInt18 : (100860778703125613375179181779812709988369 : Int) * 1099511627776 ≤ (1132188336511 : Int) * 97949780433508304960567109672690025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2906815866065797112543515567589557662656 rfl
  have hBridge19 : (rup (q11EdgeS001G010082P01LogArgument / pow2z q11EdgeS001G010082P01LogK)) = N3.frac (1132188336511) 1099511627776 := root129_rup_cert (1132188336511 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082P01LogUp = N3.frac (1132188336511) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1132188336511 : Int) * 1099511627776 = (1132188336511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G010082P01LogArgument / pow2z q11EdgeS001G010082P01LogK)) = q11EdgeS001G010082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082P01LogY_exact : logCoordinate q11EdgeS001G010082P01LogDown = q11EdgeS001G010082P01LogY := by
  have hBridge1 : q11EdgeS001G010082P01LogDown = N3.frac (566094168255) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((566094168255 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (16338354367 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G010082P01LogDown - (1 : Rat)) = N3.frac (16338354367) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((566094168255 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1115849982143 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G010082P01LogDown + (1 : Rat)) = N3.frac (1115849982143) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16338354367 : Int) * 549755813888 * (1115849982143 : Int) = (16338354367 : Int) * 549755813888 * (1115849982143 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G010082P01LogDown - (1 : Rat)) / (q11EdgeS001G010082P01LogDown + (1 : Rat))) = N3.frac (16338354367) (1115849982143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G010082P01LogDown = ((q11EdgeS001G010082P01LogDown - (1 : Rat)) / (q11EdgeS001G010082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G010082P01LogDown = N3.frac (16338354367) (1115849982143) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G010082P01LogY = N3.frac (16338354367) (1115849982143) := rfl
  have hInt23 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16338354367 : Int) * 1115849982143 = (16338354367 : Int) * 1115849982143 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G010082P01LogDown = q11EdgeS001G010082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G010082P01LogH0 : Rat := ((10370325453609072932556974258092674946210826344218765127334047638369898626569046749572301868246865379238647010625293565767532 : Rat) / 10369584312396839168099036257557885703796078974248122433589357505680163567465685213426267362163229390119209639419016541067785)
def q11EdgeS001G010082P01LogH1 : Rat := ((2776414736116638007558157530575438846395535411689569323924763277305251921148083266225671837509745123 : Rat) / 8328172756919447232641873085972764185740745698741022319730093676721669406163064873969159479253571465)
def q11EdgeS001G010082P01LogH2 : Rat := ((1337933757416871809531150585753908705646027919358117162565708289042193897312 : Rat) / 6688644344805337869582075508202855636498880556660359314277247869314246251785)
def q11EdgeS001G010082P01LogH3 : Rat := ((153507946546531746140751033835673900550586318836719 : Rat) / 1074376444319697185366601968883309608412434161517493)
def q11EdgeS001G010082P01LogH4 : Rat := ((13698735485544662619333140 : Rat) / 123266997082204808468372451)
def q11EdgeS001G010082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082P01LogP1 : Rat := ((266941823421667970689 : Rat) / 1245121182648533418872449)
def q11EdgeS001G010082P01LogP2 : Rat := ((71257937091684962770668329598979363134721 : Rat) / 1550326759480082518566525207623823388762531257601)
def q11EdgeS001G010082P01LogP3 : Rat := ((19021723660520891832624555618720639568844439554990421786192769 : Rat) / 1930344688255508764670151661819005955699532628184807882908296643380734849)
def q11EdgeS001G010082P01LogP4 : Rat := ((5077693598562531610325390955177451066809613603617282675019547363693966543595747841 : Rat) / 2403513061160013631354075926687666431671210879867538909013014048115921906540567063194562620275201)
def q11EdgeS001G010082P01LogP5 : Rat := ((1355448787976813123041773996359102999307684198508404761329542549283281453504612610995932584283823032449 : Rat) / 2992665025222753006666388530319736133851682243650251784585673161812457018027614780209600970321278323266727168663496837249)
def q11EdgeS001G010082P01LogP6 : Rat := ((361825971017220316594141867320503625299273594088532015720298468282200082961572091182164396413557529739335327030568027887361 : Rat) / 3726230615476257317302223393916648070106855922536073957388095655709968593281824813004901512632602746694506779591114990471269455584582839243052801)
theorem q11EdgeS001G010082P01LogH6_exact : hsum (q11EdgeS001G010082P01LogY ^ 2) 6 0 = q11EdgeS001G010082P01LogH6 := by
  have hBridge1 : q11EdgeS001G010082P01LogY = N3.frac (16338354367) (1115849982143) := rfl
  have hInt2 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16338354367 : Int) * (16338354367 : Int) * (1245121182648533418872449 : Int) = (266941823421667970689 : Int) * 1115849982143 * 1115849982143 := rfl
  have hBridge6 : (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) = N3.frac (266941823421667970689) (1245121182648533418872449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P01LogY ^ 2) = (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) := pow_two q11EdgeS001G010082P01LogY
  have hBridge8 : (q11EdgeS001G010082P01LogY ^ 2) = N3.frac (266941823421667970689) (1245121182648533418872449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G010082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G010082P01LogH5_exact : hsum (q11EdgeS001G010082P01LogY ^ 2) 5 1 = q11EdgeS001G010082P01LogH5 := by
  have hBridge1 : q11EdgeS001G010082P01LogY = N3.frac (16338354367) (1115849982143) := rfl
  have hInt2 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16338354367 : Int) * (16338354367 : Int) * (1245121182648533418872449 : Int) = (266941823421667970689 : Int) * 1115849982143 * 1115849982143 := rfl
  have hBridge6 : (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) = N3.frac (266941823421667970689) (1245121182648533418872449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P01LogY ^ 2) = (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) := pow_two q11EdgeS001G010082P01LogY
  have hBridge8 : (q11EdgeS001G010082P01LogY ^ 2) = N3.frac (266941823421667970689) (1245121182648533418872449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (266941823421667970689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1245121182648533418872449 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G010082P01LogY ^ 2) * q11EdgeS001G010082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082P01LogY ^ 2) * q11EdgeS001G010082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082P01LogY ^ 2) * q11EdgeS001G010082P01LogH6)) = q11EdgeS001G010082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P01LogY ^ 2) 5 0 q11EdgeS001G010082P01LogH6 q11EdgeS001G010082P01LogH5 q11EdgeS001G010082P01LogH6_exact hBridge32
theorem q11EdgeS001G010082P01LogH4_exact : hsum (q11EdgeS001G010082P01LogY ^ 2) 4 2 = q11EdgeS001G010082P01LogH4 := by
  have hBridge1 : q11EdgeS001G010082P01LogY = N3.frac (16338354367) (1115849982143) := rfl
  have hInt2 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16338354367 : Int) * (16338354367 : Int) * (1245121182648533418872449 : Int) = (266941823421667970689 : Int) * 1115849982143 * 1115849982143 := rfl
  have hBridge6 : (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) = N3.frac (266941823421667970689) (1245121182648533418872449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P01LogY ^ 2) = (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) := pow_two q11EdgeS001G010082P01LogY
  have hBridge8 : (q11EdgeS001G010082P01LogY ^ 2) = N3.frac (266941823421667970689) (1245121182648533418872449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P01LogH4 = N3.frac (13698735485544662619333140) (123266997082204808468372451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13696333009133867607596939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (266941823421667970689 : Int) * (1 : Int) * (13696333009133867607596939 : Int) = (266941823421667970689 : Int) * 1245121182648533418872449 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G010082P01LogY ^ 2) * q11EdgeS001G010082P01LogH5) = N3.frac (266941823421667970689) (13696333009133867607596939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13696333009133867607596939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123266997082204808468372451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13696333009133867607596939 + (266941823421667970689 : Int) * 9) * (123266997082204808468372451 : Int) = (13698735485544662619333140 : Int) * 9 * 13696333009133867607596939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082P01LogY ^ 2) * q11EdgeS001G010082P01LogH5)) = N3.frac (13698735485544662619333140) (123266997082204808468372451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123266997082204808468372451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123266997082204808468372451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13698735485544662619333140 : Int) * 123266997082204808468372451 = (13698735485544662619333140 : Int) * 123266997082204808468372451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082P01LogY ^ 2) * q11EdgeS001G010082P01LogH5)) = q11EdgeS001G010082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P01LogY ^ 2) 4 1 q11EdgeS001G010082P01LogH5 q11EdgeS001G010082P01LogH4 q11EdgeS001G010082P01LogH5_exact hBridge32
theorem q11EdgeS001G010082P01LogH3_exact : hsum (q11EdgeS001G010082P01LogY ^ 2) 3 3 = q11EdgeS001G010082P01LogH3 := by
  have hBridge1 : q11EdgeS001G010082P01LogY = N3.frac (16338354367) (1115849982143) := rfl
  have hInt2 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16338354367 : Int) * (16338354367 : Int) * (1245121182648533418872449 : Int) = (266941823421667970689 : Int) * 1115849982143 * 1115849982143 := rfl
  have hBridge6 : (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) = N3.frac (266941823421667970689) (1245121182648533418872449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P01LogY ^ 2) = (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) := pow_two q11EdgeS001G010082P01LogY
  have hBridge8 : (q11EdgeS001G010082P01LogY ^ 2) = N3.frac (266941823421667970689) (1245121182648533418872449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P01LogH3 = N3.frac (153507946546531746140751033835673900550586318836719) (1074376444319697185366601968883309608412434161517493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P01LogH4 = N3.frac (13698735485544662619333140) (123266997082204808468372451) := rfl
  have hInt19 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123266997082204808468372451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153482349188528169338085995554758515487490594502499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (266941823421667970689 : Int) * (13698735485544662619333140 : Int) * (153482349188528169338085995554758515487490594502499 : Int) = (3656765429082400380719754416483580442246333460 : Int) * 1245121182648533418872449 * 123266997082204808468372451 := rfl
  have hBridge23 : ((q11EdgeS001G010082P01LogY ^ 2) * q11EdgeS001G010082P01LogH4) = N3.frac (3656765429082400380719754416483580442246333460) (153482349188528169338085995554758515487490594502499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153482349188528169338085995554758515487490594502499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1074376444319697185366601968883309608412434161517493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 153482349188528169338085995554758515487490594502499 + (3656765429082400380719754416483580442246333460 : Int) * 7) * (1074376444319697185366601968883309608412434161517493 : Int) = (153507946546531746140751033835673900550586318836719 : Int) * 7 * 153482349188528169338085995554758515487490594502499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082P01LogY ^ 2) * q11EdgeS001G010082P01LogH4)) = N3.frac (153507946546531746140751033835673900550586318836719) (1074376444319697185366601968883309608412434161517493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1074376444319697185366601968883309608412434161517493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1074376444319697185366601968883309608412434161517493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153507946546531746140751033835673900550586318836719 : Int) * 1074376444319697185366601968883309608412434161517493 = (153507946546531746140751033835673900550586318836719 : Int) * 1074376444319697185366601968883309608412434161517493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082P01LogY ^ 2) * q11EdgeS001G010082P01LogH4)) = q11EdgeS001G010082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P01LogY ^ 2) 3 2 q11EdgeS001G010082P01LogH4 q11EdgeS001G010082P01LogH3 q11EdgeS001G010082P01LogH4_exact hBridge32
theorem q11EdgeS001G010082P01LogH2_exact : hsum (q11EdgeS001G010082P01LogY ^ 2) 2 4 = q11EdgeS001G010082P01LogH2 := by
  have hBridge1 : q11EdgeS001G010082P01LogY = N3.frac (16338354367) (1115849982143) := rfl
  have hInt2 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16338354367 : Int) * (16338354367 : Int) * (1245121182648533418872449 : Int) = (266941823421667970689 : Int) * 1115849982143 * 1115849982143 := rfl
  have hBridge6 : (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) = N3.frac (266941823421667970689) (1245121182648533418872449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P01LogY ^ 2) = (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) := pow_two q11EdgeS001G010082P01LogY
  have hBridge8 : (q11EdgeS001G010082P01LogY ^ 2) = N3.frac (266941823421667970689) (1245121182648533418872449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P01LogH2 = N3.frac (1337933757416871809531150585753908705646027919358117162565708289042193897312) (6688644344805337869582075508202855636498880556660359314277247869314246251785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P01LogH3 = N3.frac (153507946546531746140751033835673900550586318836719) (1074376444319697185366601968883309608412434161517493) := rfl
  have hInt19 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1074376444319697185366601968883309608412434161517493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1337728868961067573916415101640571127299776111332071862855449573862849250357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (266941823421667970689 : Int) * (153507946546531746140751033835673900550586318836719 : Int) * (1337728868961067573916415101640571127299776111332071862855449573862849250357 : Int) = (40977691160847122947096822667515669250361605209059942051743035868929391 : Int) * 1245121182648533418872449 * 1074376444319697185366601968883309608412434161517493 := rfl
  have hBridge23 : ((q11EdgeS001G010082P01LogY ^ 2) * q11EdgeS001G010082P01LogH3) = N3.frac (40977691160847122947096822667515669250361605209059942051743035868929391) (1337728868961067573916415101640571127299776111332071862855449573862849250357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1337728868961067573916415101640571127299776111332071862855449573862849250357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6688644344805337869582075508202855636498880556660359314277247869314246251785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1337728868961067573916415101640571127299776111332071862855449573862849250357 + (40977691160847122947096822667515669250361605209059942051743035868929391 : Int) * 5) * (6688644344805337869582075508202855636498880556660359314277247869314246251785 : Int) = (1337933757416871809531150585753908705646027919358117162565708289042193897312 : Int) * 5 * 1337728868961067573916415101640571127299776111332071862855449573862849250357 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082P01LogY ^ 2) * q11EdgeS001G010082P01LogH3)) = N3.frac (1337933757416871809531150585753908705646027919358117162565708289042193897312) (6688644344805337869582075508202855636498880556660359314277247869314246251785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6688644344805337869582075508202855636498880556660359314277247869314246251785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6688644344805337869582075508202855636498880556660359314277247869314246251785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1337933757416871809531150585753908705646027919358117162565708289042193897312 : Int) * 6688644344805337869582075508202855636498880556660359314277247869314246251785 = (1337933757416871809531150585753908705646027919358117162565708289042193897312 : Int) * 6688644344805337869582075508202855636498880556660359314277247869314246251785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082P01LogY ^ 2) * q11EdgeS001G010082P01LogH3)) = q11EdgeS001G010082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P01LogY ^ 2) 2 3 q11EdgeS001G010082P01LogH3 q11EdgeS001G010082P01LogH2 q11EdgeS001G010082P01LogH3_exact hBridge32
theorem q11EdgeS001G010082P01LogH1_exact : hsum (q11EdgeS001G010082P01LogY ^ 2) 1 5 = q11EdgeS001G010082P01LogH1 := by
  have hBridge1 : q11EdgeS001G010082P01LogY = N3.frac (16338354367) (1115849982143) := rfl
  have hInt2 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16338354367 : Int) * (16338354367 : Int) * (1245121182648533418872449 : Int) = (266941823421667970689 : Int) * 1115849982143 * 1115849982143 := rfl
  have hBridge6 : (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) = N3.frac (266941823421667970689) (1245121182648533418872449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P01LogY ^ 2) = (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) := pow_two q11EdgeS001G010082P01LogY
  have hBridge8 : (q11EdgeS001G010082P01LogY ^ 2) = N3.frac (266941823421667970689) (1245121182648533418872449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P01LogH1 = N3.frac (2776414736116638007558157530575438846395535411689569323924763277305251921148083266225671837509745123) (8328172756919447232641873085972764185740745698741022319730093676721669406163064873969159479253571465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P01LogH2 = N3.frac (1337933757416871809531150585753908705646027919358117162565708289042193897312) (6688644344805337869582075508202855636498880556660359314277247869314246251785) := rfl
  have hInt19 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6688644344805337869582075508202855636498880556660359314277247869314246251785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8328172756919447232641873085972764185740745698741022319730093676721669406163064873969159479253571465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (266941823421667970689 : Int) * (1337933757416871809531150585753908705646027919358117162565708289042193897312 : Int) * (8328172756919447232641873085972764185740745698741022319730093676721669406163064873969159479253571465 : Int) = (357150476822263344199835251184117815286845442561884014732051731362119093728308235952011091887968 : Int) * 1245121182648533418872449 * 6688644344805337869582075508202855636498880556660359314277247869314246251785 := rfl
  have hBridge23 : ((q11EdgeS001G010082P01LogY ^ 2) * q11EdgeS001G010082P01LogH2) = N3.frac (357150476822263344199835251184117815286845442561884014732051731362119093728308235952011091887968) (8328172756919447232641873085972764185740745698741022319730093676721669406163064873969159479253571465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8328172756919447232641873085972764185740745698741022319730093676721669406163064873969159479253571465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8328172756919447232641873085972764185740745698741022319730093676721669406163064873969159479253571465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8328172756919447232641873085972764185740745698741022319730093676721669406163064873969159479253571465 + (357150476822263344199835251184117815286845442561884014732051731362119093728308235952011091887968 : Int) * 3) * (8328172756919447232641873085972764185740745698741022319730093676721669406163064873969159479253571465 : Int) = (2776414736116638007558157530575438846395535411689569323924763277305251921148083266225671837509745123 : Int) * 3 * 8328172756919447232641873085972764185740745698741022319730093676721669406163064873969159479253571465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082P01LogY ^ 2) * q11EdgeS001G010082P01LogH2)) = N3.frac (2776414736116638007558157530575438846395535411689569323924763277305251921148083266225671837509745123) (8328172756919447232641873085972764185740745698741022319730093676721669406163064873969159479253571465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8328172756919447232641873085972764185740745698741022319730093676721669406163064873969159479253571465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8328172756919447232641873085972764185740745698741022319730093676721669406163064873969159479253571465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2776414736116638007558157530575438846395535411689569323924763277305251921148083266225671837509745123 : Int) * 8328172756919447232641873085972764185740745698741022319730093676721669406163064873969159479253571465 = (2776414736116638007558157530575438846395535411689569323924763277305251921148083266225671837509745123 : Int) * 8328172756919447232641873085972764185740745698741022319730093676721669406163064873969159479253571465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082P01LogY ^ 2) * q11EdgeS001G010082P01LogH2)) = q11EdgeS001G010082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P01LogY ^ 2) 1 4 q11EdgeS001G010082P01LogH2 q11EdgeS001G010082P01LogH1 q11EdgeS001G010082P01LogH2_exact hBridge32
theorem q11EdgeS001G010082P01LogH0_exact : hsum (q11EdgeS001G010082P01LogY ^ 2) 0 6 = q11EdgeS001G010082P01LogH0 := by
  have hBridge1 : q11EdgeS001G010082P01LogY = N3.frac (16338354367) (1115849982143) := rfl
  have hInt2 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16338354367 : Int) * (16338354367 : Int) * (1245121182648533418872449 : Int) = (266941823421667970689 : Int) * 1115849982143 * 1115849982143 := rfl
  have hBridge6 : (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) = N3.frac (266941823421667970689) (1245121182648533418872449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P01LogY ^ 2) = (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) := pow_two q11EdgeS001G010082P01LogY
  have hBridge8 : (q11EdgeS001G010082P01LogY ^ 2) = N3.frac (266941823421667970689) (1245121182648533418872449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P01LogH0 = N3.frac (10370325453609072932556974258092674946210826344218765127334047638369898626569046749572301868246865379238647010625293565767532) (10369584312396839168099036257557885703796078974248122433589357505680163567465685213426267362163229390119209639419016541067785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P01LogH1 = N3.frac (2776414736116638007558157530575438846395535411689569323924763277305251921148083266225671837509745123) (8328172756919447232641873085972764185740745698741022319730093676721669406163064873969159479253571465) := rfl
  have hInt19 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8328172756919447232641873085972764185740745698741022319730093676721669406163064873969159479253571465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10369584312396839168099036257557885703796078974248122433589357505680163567465685213426267362163229390119209639419016541067785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (266941823421667970689 : Int) * (2776414736116638007558157530575438846395535411689569323924763277305251921148083266225671837509745123 : Int) * (10369584312396839168099036257557885703796078974248122433589357505680163567465685213426267362163229390119209639419016541067785 : Int) = (741141212233764457938000534789242414747369970642693744690132689735059103361536146034506083635989119437371206277024699747 : Int) * 1245121182648533418872449 * 8328172756919447232641873085972764185740745698741022319730093676721669406163064873969159479253571465 := rfl
  have hBridge23 : ((q11EdgeS001G010082P01LogY ^ 2) * q11EdgeS001G010082P01LogH1) = N3.frac (741141212233764457938000534789242414747369970642693744690132689735059103361536146034506083635989119437371206277024699747) (10369584312396839168099036257557885703796078974248122433589357505680163567465685213426267362163229390119209639419016541067785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10369584312396839168099036257557885703796078974248122433589357505680163567465685213426267362163229390119209639419016541067785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10369584312396839168099036257557885703796078974248122433589357505680163567465685213426267362163229390119209639419016541067785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10369584312396839168099036257557885703796078974248122433589357505680163567465685213426267362163229390119209639419016541067785 + (741141212233764457938000534789242414747369970642693744690132689735059103361536146034506083635989119437371206277024699747 : Int) * 1) * (10369584312396839168099036257557885703796078974248122433589357505680163567465685213426267362163229390119209639419016541067785 : Int) = (10370325453609072932556974258092674946210826344218765127334047638369898626569046749572301868246865379238647010625293565767532 : Int) * 1 * 10369584312396839168099036257557885703796078974248122433589357505680163567465685213426267362163229390119209639419016541067785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082P01LogY ^ 2) * q11EdgeS001G010082P01LogH1)) = N3.frac (10370325453609072932556974258092674946210826344218765127334047638369898626569046749572301868246865379238647010625293565767532) (10369584312396839168099036257557885703796078974248122433589357505680163567465685213426267362163229390119209639419016541067785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10369584312396839168099036257557885703796078974248122433589357505680163567465685213426267362163229390119209639419016541067785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10369584312396839168099036257557885703796078974248122433589357505680163567465685213426267362163229390119209639419016541067785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10370325453609072932556974258092674946210826344218765127334047638369898626569046749572301868246865379238647010625293565767532 : Int) * 10369584312396839168099036257557885703796078974248122433589357505680163567465685213426267362163229390119209639419016541067785 = (10370325453609072932556974258092674946210826344218765127334047638369898626569046749572301868246865379238647010625293565767532 : Int) * 10369584312396839168099036257557885703796078974248122433589357505680163567465685213426267362163229390119209639419016541067785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082P01LogY ^ 2) * q11EdgeS001G010082P01LogH1)) = q11EdgeS001G010082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P01LogY ^ 2) 0 5 q11EdgeS001G010082P01LogH1 q11EdgeS001G010082P01LogH0 q11EdgeS001G010082P01LogH1_exact hBridge32
theorem q11EdgeS001G010082P01LogP0_exact : (q11EdgeS001G010082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G010082P01LogP0 := by
  have hBridge1 : q11EdgeS001G010082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G010082P01LogP1_exact : (q11EdgeS001G010082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G010082P01LogP1 := by
  have hBridge1 : q11EdgeS001G010082P01LogP1 = N3.frac (266941823421667970689) (1245121182648533418872449) := rfl
  have hBridge2 : q11EdgeS001G010082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082P01LogY = N3.frac (16338354367) (1115849982143) := rfl
  have hInt4 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16338354367 : Int) * (16338354367 : Int) * (1245121182648533418872449 : Int) = (266941823421667970689 : Int) * 1115849982143 * 1115849982143 := rfl
  have hBridge8 : (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) = N3.frac (266941823421667970689) (1245121182648533418872449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P01LogY ^ 2) = (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) := pow_two q11EdgeS001G010082P01LogY
  have hBridge10 : (q11EdgeS001G010082P01LogY ^ 2) = N3.frac (266941823421667970689) (1245121182648533418872449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (266941823421667970689 : Int) * (1245121182648533418872449 : Int) = (266941823421667970689 : Int) * 1 * 1245121182648533418872449 := rfl
  have hBridge15 : (q11EdgeS001G010082P01LogP0 * (q11EdgeS001G010082P01LogY ^ 2)) = N3.frac (266941823421667970689) (1245121182648533418872449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (266941823421667970689 : Int) * 1245121182648533418872449 = (266941823421667970689 : Int) * 1245121182648533418872449 := rfl
  have hBridge19 : (q11EdgeS001G010082P01LogP0 * (q11EdgeS001G010082P01LogY ^ 2)) = q11EdgeS001G010082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P01LogY ^ 2) 0 q11EdgeS001G010082P01LogP0 q11EdgeS001G010082P01LogP1 q11EdgeS001G010082P01LogP0_exact hBridge19
theorem q11EdgeS001G010082P01LogP2_exact : (q11EdgeS001G010082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G010082P01LogP2 := by
  have hBridge1 : q11EdgeS001G010082P01LogP2 = N3.frac (71257937091684962770668329598979363134721) (1550326759480082518566525207623823388762531257601) := rfl
  have hBridge2 : q11EdgeS001G010082P01LogP1 = N3.frac (266941823421667970689) (1245121182648533418872449) := rfl
  have hBridge3 : q11EdgeS001G010082P01LogY = N3.frac (16338354367) (1115849982143) := rfl
  have hInt4 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16338354367 : Int) * (16338354367 : Int) * (1245121182648533418872449 : Int) = (266941823421667970689 : Int) * 1115849982143 * 1115849982143 := rfl
  have hBridge8 : (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) = N3.frac (266941823421667970689) (1245121182648533418872449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P01LogY ^ 2) = (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) := pow_two q11EdgeS001G010082P01LogY
  have hBridge10 : (q11EdgeS001G010082P01LogY ^ 2) = N3.frac (266941823421667970689) (1245121182648533418872449) := hBridge9.trans hBridge8
  have hInt11 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1550326759480082518566525207623823388762531257601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (266941823421667970689 : Int) * (266941823421667970689 : Int) * (1550326759480082518566525207623823388762531257601 : Int) = (71257937091684962770668329598979363134721 : Int) * 1245121182648533418872449 * 1245121182648533418872449 := rfl
  have hBridge15 : (q11EdgeS001G010082P01LogP1 * (q11EdgeS001G010082P01LogY ^ 2)) = N3.frac (71257937091684962770668329598979363134721) (1550326759480082518566525207623823388762531257601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1550326759480082518566525207623823388762531257601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1550326759480082518566525207623823388762531257601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71257937091684962770668329598979363134721 : Int) * 1550326759480082518566525207623823388762531257601 = (71257937091684962770668329598979363134721 : Int) * 1550326759480082518566525207623823388762531257601 := rfl
  have hBridge19 : (q11EdgeS001G010082P01LogP1 * (q11EdgeS001G010082P01LogY ^ 2)) = q11EdgeS001G010082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P01LogY ^ 2) 1 q11EdgeS001G010082P01LogP1 q11EdgeS001G010082P01LogP2 q11EdgeS001G010082P01LogP1_exact hBridge19
theorem q11EdgeS001G010082P01LogP3_exact : (q11EdgeS001G010082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G010082P01LogP3 := by
  have hBridge1 : q11EdgeS001G010082P01LogP3 = N3.frac (19021723660520891832624555618720639568844439554990421786192769) (1930344688255508764670151661819005955699532628184807882908296643380734849) := rfl
  have hBridge2 : q11EdgeS001G010082P01LogP2 = N3.frac (71257937091684962770668329598979363134721) (1550326759480082518566525207623823388762531257601) := rfl
  have hBridge3 : q11EdgeS001G010082P01LogY = N3.frac (16338354367) (1115849982143) := rfl
  have hInt4 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16338354367 : Int) * (16338354367 : Int) * (1245121182648533418872449 : Int) = (266941823421667970689 : Int) * 1115849982143 * 1115849982143 := rfl
  have hBridge8 : (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) = N3.frac (266941823421667970689) (1245121182648533418872449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P01LogY ^ 2) = (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) := pow_two q11EdgeS001G010082P01LogY
  have hBridge10 : (q11EdgeS001G010082P01LogY ^ 2) = N3.frac (266941823421667970689) (1245121182648533418872449) := hBridge9.trans hBridge8
  have hInt11 : (1550326759480082518566525207623823388762531257601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1930344688255508764670151661819005955699532628184807882908296643380734849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71257937091684962770668329598979363134721 : Int) * (266941823421667970689 : Int) * (1930344688255508764670151661819005955699532628184807882908296643380734849 : Int) = (19021723660520891832624555618720639568844439554990421786192769 : Int) * 1550326759480082518566525207623823388762531257601 * 1245121182648533418872449 := rfl
  have hBridge15 : (q11EdgeS001G010082P01LogP2 * (q11EdgeS001G010082P01LogY ^ 2)) = N3.frac (19021723660520891832624555618720639568844439554990421786192769) (1930344688255508764670151661819005955699532628184807882908296643380734849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1930344688255508764670151661819005955699532628184807882908296643380734849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1930344688255508764670151661819005955699532628184807882908296643380734849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19021723660520891832624555618720639568844439554990421786192769 : Int) * 1930344688255508764670151661819005955699532628184807882908296643380734849 = (19021723660520891832624555618720639568844439554990421786192769 : Int) * 1930344688255508764670151661819005955699532628184807882908296643380734849 := rfl
  have hBridge19 : (q11EdgeS001G010082P01LogP2 * (q11EdgeS001G010082P01LogY ^ 2)) = q11EdgeS001G010082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P01LogY ^ 2) 2 q11EdgeS001G010082P01LogP2 q11EdgeS001G010082P01LogP3 q11EdgeS001G010082P01LogP2_exact hBridge19
theorem q11EdgeS001G010082P01LogP4_exact : (q11EdgeS001G010082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G010082P01LogP4 := by
  have hBridge1 : q11EdgeS001G010082P01LogP4 = N3.frac (5077693598562531610325390955177451066809613603617282675019547363693966543595747841) (2403513061160013631354075926687666431671210879867538909013014048115921906540567063194562620275201) := rfl
  have hBridge2 : q11EdgeS001G010082P01LogP3 = N3.frac (19021723660520891832624555618720639568844439554990421786192769) (1930344688255508764670151661819005955699532628184807882908296643380734849) := rfl
  have hBridge3 : q11EdgeS001G010082P01LogY = N3.frac (16338354367) (1115849982143) := rfl
  have hInt4 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16338354367 : Int) * (16338354367 : Int) * (1245121182648533418872449 : Int) = (266941823421667970689 : Int) * 1115849982143 * 1115849982143 := rfl
  have hBridge8 : (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) = N3.frac (266941823421667970689) (1245121182648533418872449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P01LogY ^ 2) = (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) := pow_two q11EdgeS001G010082P01LogY
  have hBridge10 : (q11EdgeS001G010082P01LogY ^ 2) = N3.frac (266941823421667970689) (1245121182648533418872449) := hBridge9.trans hBridge8
  have hInt11 : (1930344688255508764670151661819005955699532628184807882908296643380734849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2403513061160013631354075926687666431671210879867538909013014048115921906540567063194562620275201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19021723660520891832624555618720639568844439554990421786192769 : Int) * (266941823421667970689 : Int) * (2403513061160013631354075926687666431671210879867538909013014048115921906540567063194562620275201 : Int) = (5077693598562531610325390955177451066809613603617282675019547363693966543595747841 : Int) * 1930344688255508764670151661819005955699532628184807882908296643380734849 * 1245121182648533418872449 := rfl
  have hBridge15 : (q11EdgeS001G010082P01LogP3 * (q11EdgeS001G010082P01LogY ^ 2)) = N3.frac (5077693598562531610325390955177451066809613603617282675019547363693966543595747841) (2403513061160013631354075926687666431671210879867538909013014048115921906540567063194562620275201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2403513061160013631354075926687666431671210879867538909013014048115921906540567063194562620275201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2403513061160013631354075926687666431671210879867538909013014048115921906540567063194562620275201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5077693598562531610325390955177451066809613603617282675019547363693966543595747841 : Int) * 2403513061160013631354075926687666431671210879867538909013014048115921906540567063194562620275201 = (5077693598562531610325390955177451066809613603617282675019547363693966543595747841 : Int) * 2403513061160013631354075926687666431671210879867538909013014048115921906540567063194562620275201 := rfl
  have hBridge19 : (q11EdgeS001G010082P01LogP3 * (q11EdgeS001G010082P01LogY ^ 2)) = q11EdgeS001G010082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P01LogY ^ 2) 3 q11EdgeS001G010082P01LogP3 q11EdgeS001G010082P01LogP4 q11EdgeS001G010082P01LogP3_exact hBridge19
theorem q11EdgeS001G010082P01LogP5_exact : (q11EdgeS001G010082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G010082P01LogP5 := by
  have hBridge1 : q11EdgeS001G010082P01LogP5 = N3.frac (1355448787976813123041773996359102999307684198508404761329542549283281453504612610995932584283823032449) (2992665025222753006666388530319736133851682243650251784585673161812457018027614780209600970321278323266727168663496837249) := rfl
  have hBridge2 : q11EdgeS001G010082P01LogP4 = N3.frac (5077693598562531610325390955177451066809613603617282675019547363693966543595747841) (2403513061160013631354075926687666431671210879867538909013014048115921906540567063194562620275201) := rfl
  have hBridge3 : q11EdgeS001G010082P01LogY = N3.frac (16338354367) (1115849982143) := rfl
  have hInt4 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16338354367 : Int) * (16338354367 : Int) * (1245121182648533418872449 : Int) = (266941823421667970689 : Int) * 1115849982143 * 1115849982143 := rfl
  have hBridge8 : (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) = N3.frac (266941823421667970689) (1245121182648533418872449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P01LogY ^ 2) = (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) := pow_two q11EdgeS001G010082P01LogY
  have hBridge10 : (q11EdgeS001G010082P01LogY ^ 2) = N3.frac (266941823421667970689) (1245121182648533418872449) := hBridge9.trans hBridge8
  have hInt11 : (2403513061160013631354075926687666431671210879867538909013014048115921906540567063194562620275201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2992665025222753006666388530319736133851682243650251784585673161812457018027614780209600970321278323266727168663496837249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5077693598562531610325390955177451066809613603617282675019547363693966543595747841 : Int) * (266941823421667970689 : Int) * (2992665025222753006666388530319736133851682243650251784585673161812457018027614780209600970321278323266727168663496837249 : Int) = (1355448787976813123041773996359102999307684198508404761329542549283281453504612610995932584283823032449 : Int) * 2403513061160013631354075926687666431671210879867538909013014048115921906540567063194562620275201 * 1245121182648533418872449 := rfl
  have hBridge15 : (q11EdgeS001G010082P01LogP4 * (q11EdgeS001G010082P01LogY ^ 2)) = N3.frac (1355448787976813123041773996359102999307684198508404761329542549283281453504612610995932584283823032449) (2992665025222753006666388530319736133851682243650251784585673161812457018027614780209600970321278323266727168663496837249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2992665025222753006666388530319736133851682243650251784585673161812457018027614780209600970321278323266727168663496837249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2992665025222753006666388530319736133851682243650251784585673161812457018027614780209600970321278323266727168663496837249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1355448787976813123041773996359102999307684198508404761329542549283281453504612610995932584283823032449 : Int) * 2992665025222753006666388530319736133851682243650251784585673161812457018027614780209600970321278323266727168663496837249 = (1355448787976813123041773996359102999307684198508404761329542549283281453504612610995932584283823032449 : Int) * 2992665025222753006666388530319736133851682243650251784585673161812457018027614780209600970321278323266727168663496837249 := rfl
  have hBridge19 : (q11EdgeS001G010082P01LogP4 * (q11EdgeS001G010082P01LogY ^ 2)) = q11EdgeS001G010082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P01LogY ^ 2) 4 q11EdgeS001G010082P01LogP4 q11EdgeS001G010082P01LogP5 q11EdgeS001G010082P01LogP4_exact hBridge19
theorem q11EdgeS001G010082P01LogP6_exact : (q11EdgeS001G010082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G010082P01LogP6 := by
  have hBridge1 : q11EdgeS001G010082P01LogP6 = N3.frac (361825971017220316594141867320503625299273594088532015720298468282200082961572091182164396413557529739335327030568027887361) (3726230615476257317302223393916648070106855922536073957388095655709968593281824813004901512632602746694506779591114990471269455584582839243052801) := rfl
  have hBridge2 : q11EdgeS001G010082P01LogP5 = N3.frac (1355448787976813123041773996359102999307684198508404761329542549283281453504612610995932584283823032449) (2992665025222753006666388530319736133851682243650251784585673161812457018027614780209600970321278323266727168663496837249) := rfl
  have hBridge3 : q11EdgeS001G010082P01LogY = N3.frac (16338354367) (1115849982143) := rfl
  have hInt4 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16338354367 : Int) * (16338354367 : Int) * (1245121182648533418872449 : Int) = (266941823421667970689 : Int) * 1115849982143 * 1115849982143 := rfl
  have hBridge8 : (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) = N3.frac (266941823421667970689) (1245121182648533418872449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P01LogY ^ 2) = (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) := pow_two q11EdgeS001G010082P01LogY
  have hBridge10 : (q11EdgeS001G010082P01LogY ^ 2) = N3.frac (266941823421667970689) (1245121182648533418872449) := hBridge9.trans hBridge8
  have hInt11 : (2992665025222753006666388530319736133851682243650251784585673161812457018027614780209600970321278323266727168663496837249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3726230615476257317302223393916648070106855922536073957388095655709968593281824813004901512632602746694506779591114990471269455584582839243052801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1355448787976813123041773996359102999307684198508404761329542549283281453504612610995932584283823032449 : Int) * (266941823421667970689 : Int) * (3726230615476257317302223393916648070106855922536073957388095655709968593281824813004901512632602746694506779591114990471269455584582839243052801 : Int) = (361825971017220316594141867320503625299273594088532015720298468282200082961572091182164396413557529739335327030568027887361 : Int) * 2992665025222753006666388530319736133851682243650251784585673161812457018027614780209600970321278323266727168663496837249 * 1245121182648533418872449 := rfl
  have hBridge15 : (q11EdgeS001G010082P01LogP5 * (q11EdgeS001G010082P01LogY ^ 2)) = N3.frac (361825971017220316594141867320503625299273594088532015720298468282200082961572091182164396413557529739335327030568027887361) (3726230615476257317302223393916648070106855922536073957388095655709968593281824813004901512632602746694506779591114990471269455584582839243052801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3726230615476257317302223393916648070106855922536073957388095655709968593281824813004901512632602746694506779591114990471269455584582839243052801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3726230615476257317302223393916648070106855922536073957388095655709968593281824813004901512632602746694506779591114990471269455584582839243052801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (361825971017220316594141867320503625299273594088532015720298468282200082961572091182164396413557529739335327030568027887361 : Int) * 3726230615476257317302223393916648070106855922536073957388095655709968593281824813004901512632602746694506779591114990471269455584582839243052801 = (361825971017220316594141867320503625299273594088532015720298468282200082961572091182164396413557529739335327030568027887361 : Int) * 3726230615476257317302223393916648070106855922536073957388095655709968593281824813004901512632602746694506779591114990471269455584582839243052801 := rfl
  have hBridge19 : (q11EdgeS001G010082P01LogP5 * (q11EdgeS001G010082P01LogY ^ 2)) = q11EdgeS001G010082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P01LogY ^ 2) 5 q11EdgeS001G010082P01LogP5 q11EdgeS001G010082P01LogP6 q11EdgeS001G010082P01LogP5_exact hBridge19
def q11EdgeS001G010082P01LogPositive : QI := ⟨((778223662459 : Rat) / 549755813888), ((194555915615 : Rat) / 137438953472)⟩
theorem q11EdgeS001G010082P01LogPositive_exact : logPos q11EdgeS001G010082P01LogArgument q11EdgeS001G010082P01LogK = q11EdgeS001G010082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G010082P01LogArgument q11EdgeS001G010082P01LogK q11EdgeS001G010082P01LogDown q11EdgeS001G010082P01LogUp q11EdgeS001G010082P01LogY q11EdgeS001G010082P01LogH0 q11EdgeS001G010082P01LogP6 q11EdgeS001G010082P01LogPositive
    q11EdgeS001G010082P01LogDown_exact q11EdgeS001G010082P01LogUp_exact q11EdgeS001G010082P01LogY_exact q11EdgeS001G010082P01LogH0_exact q11EdgeS001G010082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P01LogDown = N3.frac (566094168255) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G010082P01LogUp = N3.frac (1132188336511) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G010082P01LogY = N3.frac (16338354367) (1115849982143) := rfl
  have hBridge7 : q11EdgeS001G010082P01LogH0 = N3.frac (10370325453609072932556974258092674946210826344218765127334047638369898626569046749572301868246865379238647010625293565767532) (10369584312396839168099036257557885703796078974248122433589357505680163567465685213426267362163229390119209639419016541067785) := rfl
  have hBridge8 : q11EdgeS001G010082P01LogP6 = N3.frac (361825971017220316594141867320503625299273594088532015720298468282200082961572091182164396413557529739335327030568027887361) (3726230615476257317302223393916648070106855922536073957388095655709968593281824813004901512632602746694506779591114990471269455584582839243052801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (566094168255 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566094168254 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G010082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1115849982143 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1115849982142 rfl
  have hInt15 : (0 : Int) * 1115849982143 ≤ (16338354367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16338354367 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G010082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10369584312396839168099036257557885703796078974248122433589357505680163567465685213426267362163229390119209639419016541067785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11570900469818345919252952583251476311369689710728185174371962276108053537825904021166959579916983228815732856786983076245109518402563255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16338354367 : Int) * (10370325453609072932556974258092674946210826344218765127334047638369898626569046749572301868246865379238647010625293565767532 : Int) * (11570900469818345919252952583251476311369689710728185174371962276108053537825904021166959579916983228815732856786983076245109518402563255 : Int) = (169434052162185052658463736846015040798135144703745306421525548300146869986751687187901773611313431602944859521221260530914958159012244 : Int) * 1115849982143 * 10369584312396839168099036257557885703796078974248122433589357505680163567465685213426267362163229390119209639419016541067785 := rfl
  have hBridge21 : (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogH0) = N3.frac (169434052162185052658463736846015040798135144703745306421525548300146869986751687187901773611313431602944859521221260530914958159012244) (11570900469818345919252952583251476311369689710728185174371962276108053537825904021166959579916983228815732856786983076245109518402563255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (11570900469818345919252952583251476311369689710728185174371962276108053537825904021166959579916983228815732856786983076245109518402563255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11570900469818345919252952583251476311369689710728185174371962276108053537825904021166959579916983228815732856786983076245109518402563255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (169434052162185052658463736846015040798135144703745306421525548300146869986751687187901773611313431602944859521221260530914958159012244 : Int) * (11570900469818345919252952583251476311369689710728185174371962276108053537825904021166959579916983228815732856786983076245109518402563255 : Int) = (338868104324370105316927473692030081596270289407490612843051096600293739973503374375803547222626863205889719042442521061829916318024488 : Int) * 1 * 11570900469818345919252952583251476311369689710728185174371962276108053537825904021166959579916983228815732856786983076245109518402563255 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogH0)) = N3.frac (338868104324370105316927473692030081596270289407490612843051096600293739973503374375803547222626863205889719042442521061829916318024488) (11570900469818345919252952583251476311369689710728185174371962276108053537825904021166959579916983228815732856786983076245109518402563255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3726230615476257317302223393916648070106855922536073957388095655709968593281824813004901512632602746694506779591114990471269455584582839243052801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4157914365739881626952159059036088603859150593263751916624833880344744330800615047357973667042563463818678142282938098958825637168598092795464707632656132543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16338354367 : Int) * (361825971017220316594141867320503625299273594088532015720298468282200082961572091182164396413557529739335327030568027887361 : Int) * (4157914365739881626952159059036088603859150593263751916624833880344744330800615047357973667042563463818678142282938098958825637168598092795464707632656132543 : Int) = (5911640933663216991827020344553484995047718407904152443663051129801894713822963669151437858655366804022401712067254280924042378455487 : Int) * 1115849982143 * 3726230615476257317302223393916648070106855922536073957388095655709968593281824813004901512632602746694506779591114990471269455584582839243052801 := rfl
  have hBridge31 : (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogP6) = N3.frac (5911640933663216991827020344553484995047718407904152443663051129801894713822963669151437858655366804022401712067254280924042378455487) (4157914365739881626952159059036088603859150593263751916624833880344744330800615047357973667042563463818678142282938098958825637168598092795464707632656132543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1115849982143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (16338354367 : Int) * (16338354367 : Int) * (1245121182648533418872449 : Int) = (266941823421667970689 : Int) * 1115849982143 * 1115849982143 := rfl
  have hBridge36 : (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) = N3.frac (266941823421667970689) (1245121182648533418872449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G010082P01LogY ^ 2) = (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogY) := pow_two q11EdgeS001G010082P01LogY
  have hBridge38 : (q11EdgeS001G010082P01LogY ^ 2) = N3.frac (266941823421667970689) (1245121182648533418872449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1245121182648533418872449 - (266941823421667970689 : Int) * 1) * (1245121182648533418872449 : Int) = (1244854240825111750901760 : Int) * 1 * 1245121182648533418872449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G010082P01LogY ^ 2)) = N3.frac (1244854240825111750901760) (1245121182648533418872449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4157914365739881626952159059036088603859150593263751916624833880344744330800615047357973667042563463818678142282938098958825637168598092795464707632656132543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1245121182648533418872449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4157022949500330705203621485420810183909756789239536985436864246357724199747398830699902049487812320834701178329964565854213595222223520161771235536346808320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1244854240825111750901760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5911640933663216991827020344553484995047718407904152443663051129801894713822963669151437858655366804022401712067254280924042378455487 : Int) * 1245121182648533418872449 * (4157022949500330705203621485420810183909756789239536985436864246357724199747398830699902049487812320834701178329964565854213595222223520161771235536346808320 : Int) = (5911640933663216991827020344553484995047718407904152443663051129801894713822963669151437858655366804022401712067254280924042378455487 : Int) * 4157914365739881626952159059036088603859150593263751916624833880344744330800615047357973667042563463818678142282938098958825637168598092795464707632656132543 * (1244854240825111750901760 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogP6) / ((1 : Rat) - (q11EdgeS001G010082P01LogY ^ 2))) = N3.frac (5911640933663216991827020344553484995047718407904152443663051129801894713822963669151437858655366804022401712067254280924042378455487) (4157022949500330705203621485420810183909756789239536985436864246357724199747398830699902049487812320834701178329964565854213595222223520161771235536346808320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4157022949500330705203621485420810183909756789239536985436864246357724199747398830699902049487812320834701178329964565854213595222223520161771235536346808320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2078511474750165352601810742710405091954878394619768492718432123178862099873699415349951024743906160417350589164982282927106797611111760080885617768173404160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5911640933663216991827020344553484995047718407904152443663051129801894713822963669151437858655366804022401712067254280924042378455487 : Int) * (2078511474750165352601810742710405091954878394619768492718432123178862099873699415349951024743906160417350589164982282927106797611111760080885617768173404160 : Int) = (5911640933663216991827020344553484995047718407904152443663051129801894713822963669151437858655366804022401712067254280924042378455487 : Int) * 1 * 4157022949500330705203621485420810183909756789239536985436864246357724199747398830699902049487812320834701178329964565854213595222223520161771235536346808320 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogP6) / ((1 : Rat) - (q11EdgeS001G010082P01LogY ^ 2)))) = N3.frac (5911640933663216991827020344553484995047718407904152443663051129801894713822963669151437858655366804022401712067254280924042378455487) (2078511474750165352601810742710405091954878394619768492718432123178862099873699415349951024743906160417350589164982282927106797611111760080885617768173404160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G010082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G010082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G010082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G010082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1132188336511 : Int) * 549755813888 - (566094168255 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G010082P01LogUp - q11EdgeS001G010082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1132188336510 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (566094168255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1132188336510 : Int) = (1 : Int) * 1099511627776 * (566094168255 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G010082P01LogUp - q11EdgeS001G010082P01LogDown) / q11EdgeS001G010082P01LogDown) = N3.frac (1) (1132188336510) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11570900469818345919252952583251476311369689710728185174371962276108053537825904021166959579916983228815732856786983076245109518402563255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2078511474750165352601810742710405091954878394619768492718432123178862099873699415349951024743906160417350589164982282927106797611111760080885617768173404160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (890790632035785151115061746875887896552090740551329354022185195648083757088728320864264724890245497321721681070706692683045770404762182891808121900645744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((338868104324370105316927473692030081596270289407490612843051096600293739973503374375803547222626863205889719042442521061829916318024488 : Int) * 2078511474750165352601810742710405091954878394619768492718432123178862099873699415349951024743906160417350589164982282927106797611111760080885617768173404160 - (5911640933663216991827020344553484995047718407904152443663051129801894713822963669151437858655366804022401712067254280924042378455487 : Int) * 11570900469818345919252952583251476311369689710728185174371962276108053537825904021166959579916983228815732856786983076245109518402563255) * (890790632035785151115061746875887896552090740551329354022185195648083757088728320864264724890245497321721681070706692683045770404762182891808121900645744640 : Int) = (26087903323967749895907484769797163500347068463761313534516306140912775038198871581667289910784867460959708577509654122375855542048525323852616175744778341 : Int) * 11570900469818345919252952583251476311369689710728185174371962276108053537825904021166959579916983228815732856786983076245109518402563255 * 2078511474750165352601810742710405091954878394619768492718432123178862099873699415349951024743906160417350589164982282927106797611111760080885617768173404160 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogP6) / ((1 : Rat) - (q11EdgeS001G010082P01LogY ^ 2))))) = N3.frac (26087903323967749895907484769797163500347068463761313534516306140912775038198871581667289910784867460959708577509654122375855542048525323852616175744778341) (890790632035785151115061746875887896552090740551329354022185195648083757088728320864264724890245497321721681070706692683045770404762182891808121900645744640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G010082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (890790632035785151115061746875887896552090740551329354022185195648083757088728320864264724890245497321721681070706692683045770404762182891808121900645744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (84952414706781878577715086639012136130532335333950934793680686535652518948433715902735207070374059421703498942442578571610047378994196213894664945664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((26087903323967749895907484769797163500347068463761313534516306140912775038198871581667289910784867460959708577509654122375855542048525323852616175744778341 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 890790632035785151115061746875887896552090740551329354022185195648083757088728320864264724890245497321721681070706692683045770404762182891808121900645744640) * (84952414706781878577715086639012136130532335333950934793680686535652518948433715902735207070374059421703498942442578571610047378994196213894664945664000000000000000000000 : Int) = (120256989808425912401251860964861190731976801963922878443762257228908756067008861997645139414965339268416535688529404297611615796522793221148501341639532069962854540738901 : Int) * 890790632035785151115061746875887896552090740551329354022185195648083757088728320864264724890245497321721681070706692683045770404762182891808121900645744640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogP6) / ((1 : Rat) - (q11EdgeS001G010082P01LogY ^ 2))))) + ((q11EdgeS001G010082P01LogK : Rat) * L2.lo)) = N3.frac (120256989808425912401251860964861190731976801963922878443762257228908756067008861997645139414965339268416535688529404297611615796522793221148501341639532069962854540738901) (84952414706781878577715086639012136130532335333950934793680686535652518948433715902735207070374059421703498942442578571610047378994196213894664945664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11570900469818345919252952583251476311369689710728185174371962276108053537825904021166959579916983228815732856786983076245109518402563255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2078511474750165352601810742710405091954878394619768492718432123178862099873699415349951024743906160417350589164982282927106797611111760080885617768173404160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6235534424250496057805432228131215275864635183859305478155296369536586299621098246049853074231718481252051767494946848781320392833335280242656853304520212480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((338868104324370105316927473692030081596270289407490612843051096600293739973503374375803547222626863205889719042442521061829916318024488 : Int) * 2078511474750165352601810742710405091954878394619768492718432123178862099873699415349951024743906160417350589164982282927106797611111760080885617768173404160 + (5911640933663216991827020344553484995047718407904152443663051129801894713822963669151437858655366804022401712067254280924042378455487 : Int) * 11570900469818345919252952583251476311369689710728185174371962276108053537825904021166959579916983228815732856786983076245109518402563255) * (6235534424250496057805432228131215275864635183859305478155296369536586299621098246049853074231718481252051767494946848781320392833335280242656853304520212480 : Int) = (182615323267774249271387863234182123804380441368396515651584429296836850182054079378449840743777010008732868669719511057455123204612080792653857484484181309 : Int) * 11570900469818345919252952583251476311369689710728185174371962276108053537825904021166959579916983228815732856786983076245109518402563255 * 2078511474750165352601810742710405091954878394619768492718432123178862099873699415349951024743906160417350589164982282927106797611111760080885617768173404160 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogP6) / ((1 : Rat) - (q11EdgeS001G010082P01LogY ^ 2))))) = N3.frac (182615323267774249271387863234182123804380441368396515651584429296836850182054079378449840743777010008732868669719511057455123204612080792653857484484181309) (6235534424250496057805432228131215275864635183859305478155296369536586299621098246049853074231718481252051767494946848781320392833335280242656853304520212480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6235534424250496057805432228131215275864635183859305478155296369536586299621098246049853074231718481252051767494946848781320392833335280242656853304520212480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1132188336510 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6235534424250496057805432228131215275864635183859305478155296369536586299621098246049853074231718481252051767494946848781320392833335280242656853304520212480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((182615323267774249271387863234182123804380441368396515651584429296836850182054079378449840743777010008732868669719511057455123204612080792653857484484181309 : Int) * 1132188336510 + (1 : Int) * 6235534424250496057805432228131215275864635183859305478155296369536586299621098246049853074231718481252051767494946848781320392833335280242656853304520212480) * (6235534424250496057805432228131215275864635183859305478155296369536586299621098246049853074231718481252051767494946848781320392833335280242656853304520212480 : Int) = (182615323273281755596238102489898860147542768153621273984896457630757225351187772841409977245254078271409630309919718287811929460651225504575153480915287357 : Int) * 6235534424250496057805432228131215275864635183859305478155296369536586299621098246049853074231718481252051767494946848781320392833335280242656853304520212480 * 1132188336510 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogP6) / ((1 : Rat) - (q11EdgeS001G010082P01LogY ^ 2))))) + ((q11EdgeS001G010082P01LogUp - q11EdgeS001G010082P01LogDown) / q11EdgeS001G010082P01LogDown)) = N3.frac (182615323273281755596238102489898860147542768153621273984896457630757225351187772841409977245254078271409630309919718287811929460651225504575153480915287357) (6235534424250496057805432228131215275864635183859305478155296369536586299621098246049853074231718481252051767494946848781320392833335280242656853304520212480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G010082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6235534424250496057805432228131215275864635183859305478155296369536586299621098246049853074231718481252051767494946848781320392833335280242656853304520212480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (594666902947473150044005606473084952913726347337656543555764805749567632639036011319146449492618415951924492597098050001270331652959373497262654619648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((182615323273281755596238102489898860147542768153621273984896457630757225351187772841409977245254078271409630309919718287811929460651225504575153480915287357 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6235534424250496057805432228131215275864635183859305478155296369536586299621098246049853074231718481252051767494946848781320392833335280242656853304520212480) * (594666902947473150044005606473084952913726347337656543555764805749567632639036011319146449492618415951924492597098050001270331652959373497262654619648000000000000000000000 : Int) = (841798928659506623542901208244909273440251889237606262482477499917631374088334863469295940396506394743645762371568124890113151491463599363451027587236355601884958754567853 : Int) * 6235534424250496057805432228131215275864635183859305478155296369536586299621098246049853074231718481252051767494946848781320392833335280242656853304520212480 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogP6) / ((1 : Rat) - (q11EdgeS001G010082P01LogY ^ 2))))) + ((q11EdgeS001G010082P01LogUp - q11EdgeS001G010082P01LogDown) / q11EdgeS001G010082P01LogDown)) + ((q11EdgeS001G010082P01LogK : Rat) * L2.hi)) = N3.frac (841798928659506623542901208244909273440251889237606262482477499917631374088334863469295940396506394743645762371568124890113151491463599363451027587236355601884958754567853) (594666902947473150044005606473084952913726347337656543555764805749567632639036011319146449492618415951924492597098050001270331652959373497262654619648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (84952414706781878577715086639012136130532335333950934793680686535652518948433715902735207070374059421703498942442578571610047378994196213894664945664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1556447324918 : Int) * 84952414706781878577715086639012136130532335333950934793680686535652518948433715902735207070374059421703498942442578571610047378994196213894664945664000000000000000000000 ≤ (120256989808425912401251860964861190731976801963922878443762257228908756067008861997645139414965339268416535688529404297611615796522793221148501341639532069962854540738901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9001079795081341562718941101509467796375060738666309811425476538266083597545792982491957105973141364368780302069890193537172707292061458361171620260911943341944315314176 rfl
  have hInt114 : (120256989808425912401251860964861190731976801963922878443762257228908756067008861997645139414965339268416535688529404297611615796522793221148501341639532069962854540738901 : Int) * 1099511627776 < ((1556447324918 : Int)+1) * 84952414706781878577715086639012136130532335333950934793680686535652518948433715902735207070374059421703498942442578571610047378994196213894664945664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75951334911700537014996145537502668334157274595284624982255209997386435350887922920243249964400918057334718640372688378072874671702134755533493325403088056658055684685823 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogP6) / ((1 : Rat) - (q11EdgeS001G010082P01LogY ^ 2))))) + ((q11EdgeS001G010082P01LogK : Rat) * L2.lo))) = N3.frac (1556447324918) 1099511627776 := root129_rdn_cert (1556447324918 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (594666902947473150044005606473084952913726347337656543555764805749567632639036011319146449492618415951924492597098050001270331652959373497262654619648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1556447324920 : Int)-1) * 594666902947473150044005606473084952913726347337656543555764805749567632639036011319146449492618415951924492597098050001270331652959373497262654619648000000000000000000000 < (841798928659506623542901208244909273440251889237606262482477499917631374088334863469295940396506394743645762371568124890113151491463599363451027587236355601884958754567853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45844552138118320446041969728390305395152444114414401687565584297341593903002342848742602971049005257680352775860072195875955159312431430380171665995214125521727471484927 rfl
  have hInt118 : (841798928659506623542901208244909273440251889237606262482477499917631374088334863469295940396506394743645762371568124890113151491463599363451027587236355601884958754567853 : Int) * 1099511627776 ≤ (1556447324920 : Int) * 594666902947473150044005606473084952913726347337656543555764805749567632639036011319146449492618415951924492597098050001270331652959373497262654619648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 548822350809354829597963636744694647518573903223242141868199221452226038736033668470403846521569410694244139821237977805394376493646942066882482953652785874478272528515072 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogP6) / ((1 : Rat) - (q11EdgeS001G010082P01LogY ^ 2))))) + ((q11EdgeS001G010082P01LogUp - q11EdgeS001G010082P01LogDown) / q11EdgeS001G010082P01LogDown)) + ((q11EdgeS001G010082P01LogK : Rat) * L2.hi))) = N3.frac (1556447324920) 1099511627776 := root129_rup_cert (1556447324920 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G010082P01LogPositive.lo = N3.frac (778223662459) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G010082P01LogPositive.hi = N3.frac (194555915615) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1556447324918 : Int) * 549755813888 = (778223662459 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogP6) / ((1 : Rat) - (q11EdgeS001G010082P01LogY ^ 2))))) + ((q11EdgeS001G010082P01LogK : Rat) * L2.lo))) = q11EdgeS001G010082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1556447324920 : Int) * 137438953472 = (194555915615 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082P01LogY * q11EdgeS001G010082P01LogP6) / ((1 : Rat) - (q11EdgeS001G010082P01LogY ^ 2))))) + ((q11EdgeS001G010082P01LogUp - q11EdgeS001G010082P01LogDown) / q11EdgeS001G010082P01LogDown)) + ((q11EdgeS001G010082P01LogK : Rat) * L2.hi))) = q11EdgeS001G010082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G010082P01LogValue : QI := ⟨((778223662459 : Rat) / 549755813888), ((194555915615 : Rat) / 137438953472)⟩
theorem q11EdgeS001G010082P01LogValue_exact : logI q11EdgeS001G010082P01LogArgument = q11EdgeS001G010082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G010082P01LogArgument q11EdgeS001G010082P01LogK q11EdgeS001G010082P01LogPositive q11EdgeS001G010082P01LogValue q11EdgeS001G010082P01LogK_exact q11EdgeS001G010082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P01LogArgument = N3.frac (100860778703125613375179181779812709988369) (24487445108377076240141777418172506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24487445108377076240141777418172506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24487445108377076240141777418172506249999 rfl
  have hInt7 : (0 : Int) * 24487445108377076240141777418172506250000 < (100860778703125613375179181779812709988369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100860778703125613375179181779812709988368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G010082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082P01LogPositive.lo = N3.frac (778223662459) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G010082P01LogPositive.hi = N3.frac (194555915615) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G010082P01LogValue.lo = N3.frac (778223662459) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G010082P01LogValue.hi = N3.frac (194555915615) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (778223662459 : Int) * 549755813888 = (778223662459 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G010082P01LogPositive.lo = q11EdgeS001G010082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (194555915615 : Int) * 137438953472 = (194555915615 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G010082P01LogPositive.hi = q11EdgeS001G010082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G010082P01AtanMagnitude : Rat := ((317283012788687019287 : Rat) / 13866091693750000000)
def q11EdgeS001G010082P01AtanReduced : Rat := ((13866091693750000000 : Rat) / 317283012788687019287)
def q11EdgeS001G010082P01AtanRatio : Rat := ((13866091693750000000 : Rat) / 317283012788687019287)
def q11EdgeS001G010082P01AtanDown : Rat := ((48051513741 : Rat) / 1099511627776)
def q11EdgeS001G010082P01AtanUp : Rat := ((24025756871 : Rat) / 549755813888)
def q11EdgeS001G010082P01AtanIndex : Nat := 0
theorem q11EdgeS001G010082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G010082P01AtanArgument = q11EdgeS001G010082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G010082P01AtanArgument = N3.frac (317283012788687019287) (13866091693750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13866091693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13866091693749999999 rfl
  have hInt5 : (0 : Int) * 13866091693750000000 ≤ (317283012788687019287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317283012788687019287 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G010082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G010082P01AtanMagnitude = N3.frac (317283012788687019287) (13866091693750000000) := rfl
  have hInt8 : (13866091693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13866091693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317283012788687019287 : Int) * 13866091693750000000 = (317283012788687019287 : Int) * 13866091693750000000 := rfl
  have hBridge11 : q11EdgeS001G010082P01AtanArgument = q11EdgeS001G010082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G010082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G010082P01AtanMagnitude = q11EdgeS001G010082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G010082P01AtanMagnitude = N3.frac (317283012788687019287) (13866091693750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13866091693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13866091693749999999 rfl
  have hInt5 : (1 : Int) * 13866091693750000000 < (317283012788687019287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303416921094937019286 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G010082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13866091693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (317283012788687019287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317283012788687019287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13866091693750000000 * (317283012788687019287 : Int) = (13866091693750000000 : Int) * 1 * (317283012788687019287 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G010082P01AtanMagnitude) = N3.frac (13866091693750000000) (317283012788687019287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G010082P01AtanReduced = N3.frac (13866091693750000000) (317283012788687019287) := rfl
  have hInt14 : (317283012788687019287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317283012788687019287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13866091693750000000 : Int) * 317283012788687019287 = (13866091693750000000 : Int) * 317283012788687019287 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G010082P01AtanMagnitude) = q11EdgeS001G010082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G010082P01AtanIndex_exact : atIdx q11EdgeS001G010082P01AtanReduced = q11EdgeS001G010082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G010082P01AtanReduced = N3.frac (13866091693750000000) (317283012788687019287) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (317283012788687019287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317283012788687019286 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13866091693750000000 : Int) * 8 < (1 : Int) * 317283012788687019287 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206354279238687019286 rfl
  have hBridge13 : q11EdgeS001G010082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G010082P01AtanIndex]
theorem q11EdgeS001G010082P01AtanRatio_exact : (q11EdgeS001G010082P01AtanReduced - (q11EdgeS001G010082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G010082P01AtanReduced * ((q11EdgeS001G010082P01AtanIndex : Rat) / 4)) = q11EdgeS001G010082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G010082P01AtanReduced = N3.frac (13866091693750000000) (317283012788687019287) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G010082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G010082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G010082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G010082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (317283012788687019287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317283012788687019287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13866091693750000000 : Int) * 1 - (0 : Int) * 317283012788687019287) * (317283012788687019287 : Int) = (13866091693750000000 : Int) * 317283012788687019287 * 1 := rfl
  have hBridge16 : (q11EdgeS001G010082P01AtanReduced - ((q11EdgeS001G010082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (13866091693750000000) (317283012788687019287) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (317283012788687019287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13866091693750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 317283012788687019287 * 1 := rfl
  have hBridge22 : (q11EdgeS001G010082P01AtanReduced * ((q11EdgeS001G010082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G010082P01AtanReduced * ((q11EdgeS001G010082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (317283012788687019287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317283012788687019287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13866091693750000000 : Int) * 1 * (317283012788687019287 : Int) = (13866091693750000000 : Int) * 317283012788687019287 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082P01AtanReduced - ((q11EdgeS001G010082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082P01AtanReduced * ((q11EdgeS001G010082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13866091693750000000) (317283012788687019287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G010082P01AtanRatio = N3.frac (13866091693750000000) (317283012788687019287) := rfl
  have hInt35 : (317283012788687019287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (317283012788687019287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13866091693750000000 : Int) * 317283012788687019287 = (13866091693750000000 : Int) * 317283012788687019287 := rfl
  have hBridge38 : ((q11EdgeS001G010082P01AtanReduced - ((q11EdgeS001G010082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082P01AtanReduced * ((q11EdgeS001G010082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G010082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G010082P01AtanDown_exact : rdn q11EdgeS001G010082P01AtanRatio = q11EdgeS001G010082P01AtanDown := by
  have hBridge1 : q11EdgeS001G010082P01AtanRatio = N3.frac (13866091693750000000) (317283012788687019287) := rfl
  have hInt2 : 0 < (317283012788687019287 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (48051513741 : Int) * 317283012788687019287 ≤ (13866091693750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284862348982387477333 rfl
  have hInt4 : (13866091693750000000 : Int) * 1099511627776 < ((48051513741 : Int)+1) * 317283012788687019287 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32420663806299541953 rfl
  have hBridge5 : (rdn q11EdgeS001G010082P01AtanRatio) = N3.frac (48051513741) 1099511627776 := root129_rdn_cert (48051513741 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082P01AtanDown = N3.frac (48051513741) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48051513741 : Int) * 1099511627776 = (48051513741 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G010082P01AtanRatio) = q11EdgeS001G010082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G010082P01AtanUp_exact : rup q11EdgeS001G010082P01AtanRatio = q11EdgeS001G010082P01AtanUp := by
  have hBridge1 : q11EdgeS001G010082P01AtanRatio = N3.frac (13866091693750000000) (317283012788687019287) := rfl
  have hInt2 : 0 < (317283012788687019287 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((48051513742 : Int)-1) * 317283012788687019287 < (13866091693750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284862348982387477332 rfl
  have hInt4 : (13866091693750000000 : Int) * 1099511627776 ≤ (48051513742 : Int) * 317283012788687019287 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32420663806299541954 rfl
  have hBridge5 : (rup q11EdgeS001G010082P01AtanRatio) = N3.frac (48051513742) 1099511627776 := root129_rup_cert (48051513742 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082P01AtanUp = N3.frac (24025756871) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48051513742 : Int) * 549755813888 = (24025756871 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G010082P01AtanRatio) = q11EdgeS001G010082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G010082P01AtanH0 : Rat := ((12903038992196144190591021482606673608060506962041022096327938354789018259203718687907833124081307072963847357374990592281 : Rat) / (5 * 2 ^ 400))
def q11EdgeS001G010082P01AtanH1 : Rat := ((10667713177317957736211612792698420834698624230509392397632653848648323621800845669563421138721837 : Rat) / (15 * 2 ^ 320))
def q11EdgeS001G010082P01AtanH2 : Rat := ((1764440260321005999774875418394714683645224797312241271569915935600590601 : Rat) / (5 * 2 ^ 240))
def q11EdgeS001G010082P01AtanH3 : Rat := ((1459333982411617676216220723989478710724194866245 : Rat) / (7 * 2 ^ 160))
def q11EdgeS001G010082P01AtanH4 : Rat := ((1207036680364155210493837 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G010082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082P01AtanP1 : Rat := ((2308947972801511815081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G010082P01AtanP2 : Rat := ((5331240741104210944573049121178439139036561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G010082P01AtanP3 : Rat := ((12309557501689397344168357892558389387914196226815976928730176441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G010082P01AtanP4 : Rat := ((28422127839609376347742724571810288453722491348997877969232804662165871147723294706721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G010082P01AtanP5 : Rat := ((65625214457971482063494863160341635702721485075589485481572172122117160851969900122545054340941428279859401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G010082P01AtanP6 : Rat := ((151525205887397717499629445704535733644926712214255379641551091187371163950651566271993785700745878231572554774983464130991426481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G010082P01AtanH6_exact : hsum (-q11EdgeS001G010082P01AtanDown ^ 2) 6 0 = q11EdgeS001G010082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G010082P01AtanDown = N3.frac (48051513741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48051513741 : Int) * (48051513741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2308947972801511815081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P01AtanDown ^ 2) = (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) := pow_two q11EdgeS001G010082P01AtanDown
  have hBridge8 : (q11EdgeS001G010082P01AtanDown ^ 2) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P01AtanDown ^ 2)) = N3.frac (-2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G010082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G010082P01AtanH5_exact : hsum (-q11EdgeS001G010082P01AtanDown ^ 2) 5 1 = q11EdgeS001G010082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G010082P01AtanDown = N3.frac (48051513741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48051513741 : Int) * (48051513741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2308947972801511815081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P01AtanDown ^ 2) = (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) := pow_two q11EdgeS001G010082P01AtanDown
  have hBridge8 : (q11EdgeS001G010082P01AtanDown ^ 2) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P01AtanDown ^ 2)) = N3.frac (-2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2308947972801511815081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P01AtanDown ^ 2)) * q11EdgeS001G010082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082P01AtanDown ^ 2)) * q11EdgeS001G010082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082P01AtanDown ^ 2)) * q11EdgeS001G010082P01AtanH6)) = q11EdgeS001G010082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P01AtanDown ^ 2) 5 0 q11EdgeS001G010082P01AtanH6 q11EdgeS001G010082P01AtanH5 q11EdgeS001G010082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_382ede1de925cc00 : q11EdgeS001G010082P01AtanH4 = N3.frac (1207036680364155210493837) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G010082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P01AtanH4_exact : hsum (-q11EdgeS001G010082P01AtanDown ^ 2) 4 2 = q11EdgeS001G010082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G010082P01AtanDown = N3.frac (48051513741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48051513741 : Int) * (48051513741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2308947972801511815081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P01AtanDown ^ 2) = (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) := pow_two q11EdgeS001G010082P01AtanDown
  have hBridge8 : (q11EdgeS001G010082P01AtanDown ^ 2) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P01AtanDown ^ 2)) = N3.frac (-2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P01AtanH4 = N3.frac (1207036680364155210493837) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_382ede1de925cc00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2308947972801511815081 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-209904361163773801371 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P01AtanDown ^ 2)) * q11EdgeS001G010082P01AtanH5) = N3.frac (-209904361163773801371) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-209904361163773801371 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207036680364155210493837 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082P01AtanDown ^ 2)) * q11EdgeS001G010082P01AtanH5)) = N3.frac (1207036680364155210493837) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207036680364155210493837 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207036680364155210493837 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082P01AtanDown ^ 2)) * q11EdgeS001G010082P01AtanH5)) = q11EdgeS001G010082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P01AtanDown ^ 2) 4 1 q11EdgeS001G010082P01AtanH5 q11EdgeS001G010082P01AtanH4 q11EdgeS001G010082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6fb5352447957b0c : q11EdgeS001G010082P01AtanH3 = N3.frac (1459333982411617676216220723989478710724194866245) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G010082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P01AtanH3_exact : hsum (-q11EdgeS001G010082P01AtanDown ^ 2) 3 3 = q11EdgeS001G010082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G010082P01AtanDown = N3.frac (48051513741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48051513741 : Int) * (48051513741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2308947972801511815081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P01AtanDown ^ 2) = (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) := pow_two q11EdgeS001G010082P01AtanDown
  have hBridge8 : (q11EdgeS001G010082P01AtanDown ^ 2) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P01AtanDown ^ 2)) = N3.frac (-2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P01AtanH3 = N3.frac (1459333982411617676216220723989478710724194866245) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6fb5352447957b0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P01AtanH4 = N3.frac (1207036680364155210493837) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_382ede1de925cc00
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2308947972801511815081 : Int) * (1207036680364155210493837 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-309664988469320283923444103829186990248239533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P01AtanDown ^ 2)) * q11EdgeS001G010082P01AtanH4) = N3.frac (-309664988469320283923444103829186990248239533) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-309664988469320283923444103829186990248239533 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1459333982411617676216220723989478710724194866245 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082P01AtanDown ^ 2)) * q11EdgeS001G010082P01AtanH4)) = N3.frac (1459333982411617676216220723989478710724194866245) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1459333982411617676216220723989478710724194866245 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1459333982411617676216220723989478710724194866245 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082P01AtanDown ^ 2)) * q11EdgeS001G010082P01AtanH4)) = q11EdgeS001G010082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P01AtanDown ^ 2) 3 2 q11EdgeS001G010082P01AtanH4 q11EdgeS001G010082P01AtanH3 q11EdgeS001G010082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cd897ec05c5c8d8c : q11EdgeS001G010082P01AtanH2 = N3.frac (1764440260321005999774875418394714683645224797312241271569915935600590601) (((5 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G010082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P01AtanH2_exact : hsum (-q11EdgeS001G010082P01AtanDown ^ 2) 2 4 = q11EdgeS001G010082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G010082P01AtanDown = N3.frac (48051513741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48051513741 : Int) * (48051513741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2308947972801511815081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P01AtanDown ^ 2) = (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) := pow_two q11EdgeS001G010082P01AtanDown
  have hBridge8 : (q11EdgeS001G010082P01AtanDown ^ 2) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P01AtanDown ^ 2)) = N3.frac (-2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P01AtanH2 = N3.frac (1764440260321005999774875418394714683645224797312241271569915935600590601) (((5 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cd897ec05c5c8d8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P01AtanH3 = N3.frac (1459333982411617676216220723989478710724194866245) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6fb5352447957b0c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2308947972801511815081 : Int) * (1459333982411617676216220723989478710724194866245 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (-481360891475665961684416469640766436451819912675537310338053138405835 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P01AtanDown ^ 2)) * q11EdgeS001G010082P01AtanH3) = N3.frac (-481360891475665961684416469640766436451819912675537310338053138405835) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 240 : Nat) : Int) + (-481360891475665961684416469640766436451819912675537310338053138405835 : Int) * 5) * (((5 * 2 ^ 240 : Nat) : Int) : Int) = (1764440260321005999774875418394714683645224797312241271569915935600590601 : Int) * 5 * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082P01AtanDown ^ 2)) * q11EdgeS001G010082P01AtanH3)) = N3.frac (1764440260321005999774875418394714683645224797312241271569915935600590601) (((5 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (1764440260321005999774875418394714683645224797312241271569915935600590601 : Int) * ((5 * 2 ^ 240 : Nat) : Int) = (1764440260321005999774875418394714683645224797312241271569915935600590601 : Int) * ((5 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082P01AtanDown ^ 2)) * q11EdgeS001G010082P01AtanH3)) = q11EdgeS001G010082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P01AtanDown ^ 2) 2 3 q11EdgeS001G010082P01AtanH3 q11EdgeS001G010082P01AtanH2 q11EdgeS001G010082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a3f88ac182b4e509 : q11EdgeS001G010082P01AtanH1 = N3.frac (10667713177317957736211612792698420834698624230509392397632653848648323621800845669563421138721837) (((15 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G010082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P01AtanH1_exact : hsum (-q11EdgeS001G010082P01AtanDown ^ 2) 1 5 = q11EdgeS001G010082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G010082P01AtanDown = N3.frac (48051513741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48051513741 : Int) * (48051513741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2308947972801511815081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P01AtanDown ^ 2) = (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) := pow_two q11EdgeS001G010082P01AtanDown
  have hBridge8 : (q11EdgeS001G010082P01AtanDown ^ 2) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P01AtanDown ^ 2)) = N3.frac (-2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P01AtanH1 = N3.frac (10667713177317957736211612792698420834698624230509392397632653848648323621800845669563421138721837) (((15 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3f88ac182b4e509
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P01AtanH2 = N3.frac (1764440260321005999774875418394714683645224797312241271569915935600590601) (((5 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cd897ec05c5c8d8c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt22 : (((5 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-2308947972801511815081 : Int) * (1764440260321005999774875418394714683645224797312241271569915935600590601 : Int) * (((5 * 2 ^ 320 : Nat) : Int) : Int) = (-4074000762197558587831912716446579438299460424623817367518063487591669034119026850463098653681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((5 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P01AtanDown ^ 2)) * q11EdgeS001G010082P01AtanH2) = N3.frac (-4074000762197558587831912716446579438299460424623817367518063487591669034119026850463098653681) (((5 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 320 : Nat) : Int) + (-4074000762197558587831912716446579438299460424623817367518063487591669034119026850463098653681 : Int) * 3) * (((15 * 2 ^ 320 : Nat) : Int) : Int) = (10667713177317957736211612792698420834698624230509392397632653848648323621800845669563421138721837 : Int) * 3 * ((5 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082P01AtanDown ^ 2)) * q11EdgeS001G010082P01AtanH2)) = N3.frac (10667713177317957736211612792698420834698624230509392397632653848648323621800845669563421138721837) (((15 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt31 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt32 : (10667713177317957736211612792698420834698624230509392397632653848648323621800845669563421138721837 : Int) * ((15 * 2 ^ 320 : Nat) : Int) = (10667713177317957736211612792698420834698624230509392397632653848648323621800845669563421138721837 : Int) * ((15 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082P01AtanDown ^ 2)) * q11EdgeS001G010082P01AtanH2)) = q11EdgeS001G010082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P01AtanDown ^ 2) 1 4 q11EdgeS001G010082P01AtanH2 q11EdgeS001G010082P01AtanH1 q11EdgeS001G010082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_773856b4d231f20f : q11EdgeS001G010082P01AtanH0 = N3.frac (12903038992196144190591021482606673608060506962041022096327938354789018259203718687907833124081307072963847357374990592281) (((5 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G010082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P01AtanH0_exact : hsum (-q11EdgeS001G010082P01AtanDown ^ 2) 0 6 = q11EdgeS001G010082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G010082P01AtanDown = N3.frac (48051513741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48051513741 : Int) * (48051513741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2308947972801511815081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P01AtanDown ^ 2) = (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) := pow_two q11EdgeS001G010082P01AtanDown
  have hBridge8 : (q11EdgeS001G010082P01AtanDown ^ 2) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P01AtanDown ^ 2)) = N3.frac (-2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P01AtanH0 = N3.frac (12903038992196144190591021482606673608060506962041022096327938354789018259203718687907833124081307072963847357374990592281) (((5 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_773856b4d231f20f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P01AtanH1 = N3.frac (10667713177317957736211612792698420834698624230509392397632653848648323621800845669563421138721837) (((15 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3f88ac182b4e509
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt22 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-2308947972801511815081 : Int) * (10667713177317957736211612792698420834698624230509392397632653848648323621800845669563421138721837 : Int) * (((5 * 2 ^ 400 : Nat) : Int) : Int) = (-8210398238398757688574377408385763588022002105095467825358427914219850880487285240393642319382084215668502488746874599 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((15 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P01AtanDown ^ 2)) * q11EdgeS001G010082P01AtanH1) = N3.frac (-8210398238398757688574377408385763588022002105095467825358427914219850880487285240393642319382084215668502488746874599) (((5 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 400 : Nat) : Int) + (-8210398238398757688574377408385763588022002105095467825358427914219850880487285240393642319382084215668502488746874599 : Int) * 1) * (((5 * 2 ^ 400 : Nat) : Int) : Int) = (12903038992196144190591021482606673608060506962041022096327938354789018259203718687907833124081307072963847357374990592281 : Int) * 1 * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082P01AtanDown ^ 2)) * q11EdgeS001G010082P01AtanH1)) = N3.frac (12903038992196144190591021482606673608060506962041022096327938354789018259203718687907833124081307072963847357374990592281) (((5 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (12903038992196144190591021482606673608060506962041022096327938354789018259203718687907833124081307072963847357374990592281 : Int) * ((5 * 2 ^ 400 : Nat) : Int) = (12903038992196144190591021482606673608060506962041022096327938354789018259203718687907833124081307072963847357374990592281 : Int) * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082P01AtanDown ^ 2)) * q11EdgeS001G010082P01AtanH1)) = q11EdgeS001G010082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P01AtanDown ^ 2) 0 5 q11EdgeS001G010082P01AtanH1 q11EdgeS001G010082P01AtanH0 q11EdgeS001G010082P01AtanH1_exact hBridge33
theorem q11EdgeS001G010082P01AtanP0_exact : (q11EdgeS001G010082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G010082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G010082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9ffe889fb3bf215c : q11EdgeS001G010082P01AtanP1 = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G010082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P01AtanP1_exact : (q11EdgeS001G010082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G010082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G010082P01AtanP1 = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ffe889fb3bf215c
  have hBridge2 : q11EdgeS001G010082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082P01AtanDown = N3.frac (48051513741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48051513741 : Int) * (48051513741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2308947972801511815081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P01AtanDown ^ 2) = (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) := pow_two q11EdgeS001G010082P01AtanDown
  have hBridge10 : (q11EdgeS001G010082P01AtanDown ^ 2) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2308947972801511815081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2308947972801511815081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P01AtanP0 * (q11EdgeS001G010082P01AtanDown ^ 2)) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2308947972801511815081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2308947972801511815081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P01AtanP0 * (q11EdgeS001G010082P01AtanDown ^ 2)) = q11EdgeS001G010082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P01AtanDown ^ 2) 0 q11EdgeS001G010082P01AtanP0 q11EdgeS001G010082P01AtanP1 q11EdgeS001G010082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1545fb2c6de27fad : q11EdgeS001G010082P01AtanP2 = N3.frac (5331240741104210944573049121178439139036561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G010082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P01AtanP2_exact : (q11EdgeS001G010082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G010082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G010082P01AtanP2 = N3.frac (5331240741104210944573049121178439139036561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1545fb2c6de27fad
  have hBridge2 : q11EdgeS001G010082P01AtanP1 = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9ffe889fb3bf215c
  have hBridge3 : q11EdgeS001G010082P01AtanDown = N3.frac (48051513741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48051513741 : Int) * (48051513741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2308947972801511815081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P01AtanDown ^ 2) = (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) := pow_two q11EdgeS001G010082P01AtanDown
  have hBridge10 : (q11EdgeS001G010082P01AtanDown ^ 2) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2308947972801511815081 : Int) * (2308947972801511815081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5331240741104210944573049121178439139036561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P01AtanP1 * (q11EdgeS001G010082P01AtanDown ^ 2)) = N3.frac (5331240741104210944573049121178439139036561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5331240741104210944573049121178439139036561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5331240741104210944573049121178439139036561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P01AtanP1 * (q11EdgeS001G010082P01AtanDown ^ 2)) = q11EdgeS001G010082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P01AtanDown ^ 2) 1 q11EdgeS001G010082P01AtanP1 q11EdgeS001G010082P01AtanP2 q11EdgeS001G010082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_84cffa0daacb4877 : q11EdgeS001G010082P01AtanP3 = N3.frac (12309557501689397344168357892558389387914196226815976928730176441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G010082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P01AtanP3_exact : (q11EdgeS001G010082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G010082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G010082P01AtanP3 = N3.frac (12309557501689397344168357892558389387914196226815976928730176441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_84cffa0daacb4877
  have hBridge2 : q11EdgeS001G010082P01AtanP2 = N3.frac (5331240741104210944573049121178439139036561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1545fb2c6de27fad
  have hBridge3 : q11EdgeS001G010082P01AtanDown = N3.frac (48051513741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48051513741 : Int) * (48051513741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2308947972801511815081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P01AtanDown ^ 2) = (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) := pow_two q11EdgeS001G010082P01AtanDown
  have hBridge10 : (q11EdgeS001G010082P01AtanDown ^ 2) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5331240741104210944573049121178439139036561 : Int) * (2308947972801511815081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (12309557501689397344168357892558389387914196226815976928730176441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P01AtanP2 * (q11EdgeS001G010082P01AtanDown ^ 2)) = N3.frac (12309557501689397344168357892558389387914196226815976928730176441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12309557501689397344168357892558389387914196226815976928730176441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (12309557501689397344168357892558389387914196226815976928730176441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P01AtanP2 * (q11EdgeS001G010082P01AtanDown ^ 2)) = q11EdgeS001G010082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P01AtanDown ^ 2) 2 q11EdgeS001G010082P01AtanP2 q11EdgeS001G010082P01AtanP3 q11EdgeS001G010082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_539f9944095b211d : q11EdgeS001G010082P01AtanP4 = N3.frac (28422127839609376347742724571810288453722491348997877969232804662165871147723294706721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G010082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P01AtanP4_exact : (q11EdgeS001G010082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G010082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G010082P01AtanP4 = N3.frac (28422127839609376347742724571810288453722491348997877969232804662165871147723294706721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_539f9944095b211d
  have hBridge2 : q11EdgeS001G010082P01AtanP3 = N3.frac (12309557501689397344168357892558389387914196226815976928730176441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_84cffa0daacb4877
  have hBridge3 : q11EdgeS001G010082P01AtanDown = N3.frac (48051513741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48051513741 : Int) * (48051513741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2308947972801511815081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P01AtanDown ^ 2) = (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) := pow_two q11EdgeS001G010082P01AtanDown
  have hBridge10 : (q11EdgeS001G010082P01AtanDown ^ 2) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12309557501689397344168357892558389387914196226815976928730176441 : Int) * (2308947972801511815081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (28422127839609376347742724571810288453722491348997877969232804662165871147723294706721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P01AtanP3 * (q11EdgeS001G010082P01AtanDown ^ 2)) = N3.frac (28422127839609376347742724571810288453722491348997877969232804662165871147723294706721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28422127839609376347742724571810288453722491348997877969232804662165871147723294706721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (28422127839609376347742724571810288453722491348997877969232804662165871147723294706721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P01AtanP3 * (q11EdgeS001G010082P01AtanDown ^ 2)) = q11EdgeS001G010082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P01AtanDown ^ 2) 3 q11EdgeS001G010082P01AtanP3 q11EdgeS001G010082P01AtanP4 q11EdgeS001G010082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_23edfab4c6d2accf : q11EdgeS001G010082P01AtanP5 = N3.frac (65625214457971482063494863160341635702721485075589485481572172122117160851969900122545054340941428279859401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G010082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P01AtanP5_exact : (q11EdgeS001G010082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G010082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G010082P01AtanP5 = N3.frac (65625214457971482063494863160341635702721485075589485481572172122117160851969900122545054340941428279859401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23edfab4c6d2accf
  have hBridge2 : q11EdgeS001G010082P01AtanP4 = N3.frac (28422127839609376347742724571810288453722491348997877969232804662165871147723294706721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_539f9944095b211d
  have hBridge3 : q11EdgeS001G010082P01AtanDown = N3.frac (48051513741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48051513741 : Int) * (48051513741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2308947972801511815081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P01AtanDown ^ 2) = (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) := pow_two q11EdgeS001G010082P01AtanDown
  have hBridge10 : (q11EdgeS001G010082P01AtanDown ^ 2) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28422127839609376347742724571810288453722491348997877969232804662165871147723294706721 : Int) * (2308947972801511815081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (65625214457971482063494863160341635702721485075589485481572172122117160851969900122545054340941428279859401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P01AtanP4 * (q11EdgeS001G010082P01AtanDown ^ 2)) = N3.frac (65625214457971482063494863160341635702721485075589485481572172122117160851969900122545054340941428279859401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65625214457971482063494863160341635702721485075589485481572172122117160851969900122545054340941428279859401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (65625214457971482063494863160341635702721485075589485481572172122117160851969900122545054340941428279859401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P01AtanP4 * (q11EdgeS001G010082P01AtanDown ^ 2)) = q11EdgeS001G010082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P01AtanDown ^ 2) 4 q11EdgeS001G010082P01AtanP4 q11EdgeS001G010082P01AtanP5 q11EdgeS001G010082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d6ef923aa8ee4c7d : q11EdgeS001G010082P01AtanP6 = N3.frac (151525205887397717499629445704535733644926712214255379641551091187371163950651566271993785700745878231572554774983464130991426481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G010082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P01AtanP6_exact : (q11EdgeS001G010082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G010082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G010082P01AtanP6 = N3.frac (151525205887397717499629445704535733644926712214255379641551091187371163950651566271993785700745878231572554774983464130991426481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d6ef923aa8ee4c7d
  have hBridge2 : q11EdgeS001G010082P01AtanP5 = N3.frac (65625214457971482063494863160341635702721485075589485481572172122117160851969900122545054340941428279859401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23edfab4c6d2accf
  have hBridge3 : q11EdgeS001G010082P01AtanDown = N3.frac (48051513741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48051513741 : Int) * (48051513741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2308947972801511815081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P01AtanDown ^ 2) = (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanDown) := pow_two q11EdgeS001G010082P01AtanDown
  have hBridge10 : (q11EdgeS001G010082P01AtanDown ^ 2) = N3.frac (2308947972801511815081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65625214457971482063494863160341635702721485075589485481572172122117160851969900122545054340941428279859401 : Int) * (2308947972801511815081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (151525205887397717499629445704535733644926712214255379641551091187371163950651566271993785700745878231572554774983464130991426481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P01AtanP5 * (q11EdgeS001G010082P01AtanDown ^ 2)) = N3.frac (151525205887397717499629445704535733644926712214255379641551091187371163950651566271993785700745878231572554774983464130991426481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151525205887397717499629445704535733644926712214255379641551091187371163950651566271993785700745878231572554774983464130991426481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (151525205887397717499629445704535733644926712214255379641551091187371163950651566271993785700745878231572554774983464130991426481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P01AtanP5 * (q11EdgeS001G010082P01AtanDown ^ 2)) = q11EdgeS001G010082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P01AtanDown ^ 2) 5 q11EdgeS001G010082P01AtanP5 q11EdgeS001G010082P01AtanP6 q11EdgeS001G010082P01AtanP5_exact hBridge19
def q11EdgeS001G010082P01AtanSeries : QI := ⟨((9744107995673709247650155321025510879969835999342328777248751174289351368985508943382945946063679332118261374423272202924291840948939753460078498068666470543 : Rat) / (65 * 2 ^ 520)), ((9744107995876622976230849944126769911561196536013109969169093568107645680652797233841325613790475055036203723208659771382397229523074769260383771663203086193 : Rat) / (65 * 2 ^ 520))⟩
def q11EdgeS001G010082P01AtanShifted : QI := ⟨((9744107995673709247650155321025510879969835999342328777248751174289351368985508943382945946063679332118261374423272202924291840948939753460078498068666470543 : Rat) / (65 * 2 ^ 520)), ((9744107995876622976230849944126769911561196536013109969169093568107645680652797233841325613790475055036203723208659771382397229523074769260383771663203086193 : Rat) / (65 * 2 ^ 520))⟩
def q11EdgeS001G010082P01AtanPositive : QI := ⟨((6498524815323499114404140998324165205935426198003137349463216788965752660632206109497080695626966786944259908183254633917953133913058040163074468480556914588802701829812499 : Rat) / (1239776611328125 * 2 ^ 520)), ((6498524815327369386653290783230027692017043923690574551720881004627594652832940984271556373785324690069791262904188050926198907975696335436499334139211901356944320169299693 : Rat) / (1239776611328125 * 2 ^ 520))⟩
def q11EdgeS001G010082P01AtanValue : QI := ⟨((1679087868895 : Rat) / 1099511627776), ((1679087868897 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_625d4a69ecddee2a : q11EdgeS001G010082P01AtanSeries.lo = N3.frac (9744107995673709247650155321025510879969835999342328777248751174289351368985508943382945946063679332118261374423272202924291840948939753460078498068666470543) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d983efd995750871 : q11EdgeS001G010082P01AtanSeries.hi = N3.frac (9744107995876622976230849944126769911561196536013109969169093568107645680652797233841325613790475055036203723208659771382397229523074769260383771663203086193) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P01AtanSeries_exact : atser q11EdgeS001G010082P01AtanRatio = q11EdgeS001G010082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G010082P01AtanRatio q11EdgeS001G010082P01AtanDown q11EdgeS001G010082P01AtanUp q11EdgeS001G010082P01AtanH0 q11EdgeS001G010082P01AtanP6 q11EdgeS001G010082P01AtanSeries
    q11EdgeS001G010082P01AtanDown_exact q11EdgeS001G010082P01AtanUp_exact q11EdgeS001G010082P01AtanH0_exact q11EdgeS001G010082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P01AtanDown = N3.frac (48051513741) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G010082P01AtanUp = N3.frac (24025756871) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G010082P01AtanH0 = N3.frac (12903038992196144190591021482606673608060506962041022096327938354789018259203718687907833124081307072963847357374990592281) (((5 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_773856b4d231f20f
  have hBridge7 : q11EdgeS001G010082P01AtanP6 = N3.frac (151525205887397717499629445704535733644926712214255379641551091187371163950651566271993785700745878231572554774983464130991426481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d6ef923aa8ee4c7d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (48051513741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48051513741 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G010082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt14 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt15 : (48051513741 : Int) * (12903038992196144190591021482606673608060506962041022096327938354789018259203718687907833124081307072963847357374990592281 : Int) * (((5 * 2 ^ 440 : Nat) : Int) : Int) = (620010555434171814341401791682700769376021498645940338667386555497345444038027388250301733903327884817762800889130898134736200033221 : Int) * 1099511627776 * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanH0) = N3.frac (620010555434171814341401791682700769376021498645940338667386555497345444038027388250301733903327884817762800889130898134736200033221) (((5 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48051513741 : Int) * (151525205887397717499629445704535733644926712214255379641551091187371163950651566271993785700745878231572554774983464130991426481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7281015512806145521165480472679712231264711926901244910929163912743509490241897582621881537065999881793521395808593089738115153504962775421 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanP6) = N3.frac (7281015512806145521165480472679712231264711926901244910929163912743509490241897582621881537065999881793521395808593089738115153504962775421) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7281015512806145521165480472679712231264711926901244910929163912743509490241897582621881537065999881793521395808593089738115153504962775421 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7281015512806145521165480472679712231264711926901244910929163912743509490241897582621881537065999881793521395808593089738115153504962775421 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanP6) / (13 : Rat)) = N3.frac (7281015512806145521165480472679712231264711926901244910929163912743509490241897582621881537065999881793521395808593089738115153504962775421) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt32 : ((620010555434171814341401791682700769376021498645940338667386555497345444038027388250301733903327884817762800889130898134736200033221 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7281015512806145521165480472679712231264711926901244910929163912743509490241897582621881537065999881793521395808593089738115153504962775421 : Int) * ((5 * 2 ^ 440 : Nat) : Int)) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (9744107995673709247650155321025510879969835999342328777248751174289351368985508943382945946063679332118261374423272202924291840948939753460078498068666470543 : Int) * ((5 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanH0) - ((q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanP6) / (13 : Rat))) = N3.frac (9744107995673709247650155321025510879969835999342328777248751174289351368985508943382945946063679332118261374423272202924291840948939753460078498068666470543) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt37 : ((620010555434171814341401791682700769376021498645940338667386555497345444038027388250301733903327884817762800889130898134736200033221 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7281015512806145521165480472679712231264711926901244910929163912743509490241897582621881537065999881793521395808593089738115153504962775421 : Int) * ((5 * 2 ^ 440 : Nat) : Int)) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (9744107995673709320460310449086966091624640726139451089895870443301800478277148070818040848482655158337076745083271020859505799034870650841230033118294224753 : Int) * ((5 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanH0) + ((q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanP6) / (13 : Rat))) = N3.frac (9744107995673709320460310449086966091624640726139451089895870443301800478277148070818040848482655158337076745083271020859505799034870650841230033118294224753) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24025756871 : Int) * 1099511627776 - (48051513741 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G010082P01AtanUp - q11EdgeS001G010082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt47 : ((9744107995673709320460310449086966091624640726139451089895870443301800478277148070818040848482655158337076745083271020859505799034870650841230033118294224753 : Int) * 1099511627776 + (1 : Int) * ((65 * 2 ^ 520 : Nat) : Int)) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (9744107995876622976230849944126769911561196536013109969169093568107645680652797233841325613790475055036203723208659771382397229523074769260383771663203086193 : Int) * ((65 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanH0) + ((q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G010082P01AtanUp - q11EdgeS001G010082P01AtanDown)) = N3.frac (9744107995876622976230849944126769911561196536013109969169093568107645680652797233841325613790475055036203723208659771382397229523074769260383771663203086193) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G010082P01AtanSeries.lo = N3.frac (9744107995673709247650155321025510879969835999342328777248751174289351368985508943382945946063679332118261374423272202924291840948939753460078498068666470543) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_625d4a69ecddee2a
  have hBridge52 : q11EdgeS001G010082P01AtanSeries.hi = N3.frac (9744107995876622976230849944126769911561196536013109969169093568107645680652797233841325613790475055036203723208659771382397229523074769260383771663203086193) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d983efd995750871
  have hInt53 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt54 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt55 : (9744107995673709247650155321025510879969835999342328777248751174289351368985508943382945946063679332118261374423272202924291840948939753460078498068666470543 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (9744107995673709247650155321025510879969835999342328777248751174289351368985508943382945946063679332118261374423272202924291840948939753460078498068666470543 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanH0) - ((q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanP6) / (13 : Rat))) = q11EdgeS001G010082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt58 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt59 : (9744107995876622976230849944126769911561196536013109969169093568107645680652797233841325613790475055036203723208659771382397229523074769260383771663203086193 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (9744107995876622976230849944126769911561196536013109969169093568107645680652797233841325613790475055036203723208659771382397229523074769260383771663203086193 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanH0) + ((q11EdgeS001G010082P01AtanDown * q11EdgeS001G010082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G010082P01AtanUp - q11EdgeS001G010082P01AtanDown)) = q11EdgeS001G010082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_38823d967e4cdb0f : q11EdgeS001G010082P01AtanShifted.lo = N3.frac (9744107995673709247650155321025510879969835999342328777248751174289351368985508943382945946063679332118261374423272202924291840948939753460078498068666470543) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5d44bb00119c7b0 : q11EdgeS001G010082P01AtanShifted.hi = N3.frac (9744107995876622976230849944126769911561196536013109969169093568107645680652797233841325613790475055036203723208659771382397229523074769260383771663203086193) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P01AtanShifted_exact : atanS q11EdgeS001G010082P01AtanReduced = q11EdgeS001G010082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G010082P01AtanReduced q11EdgeS001G010082P01AtanRatio q11EdgeS001G010082P01AtanIndex q11EdgeS001G010082P01AtanSeries q11EdgeS001G010082P01AtanShifted
    q11EdgeS001G010082P01AtanIndex_exact q11EdgeS001G010082P01AtanRatio_exact q11EdgeS001G010082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P01AtanSeries.lo = N3.frac (9744107995673709247650155321025510879969835999342328777248751174289351368985508943382945946063679332118261374423272202924291840948939753460078498068666470543) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_625d4a69ecddee2a
  have hBridge5 : q11EdgeS001G010082P01AtanSeries.hi = N3.frac (9744107995876622976230849944126769911561196536013109969169093568107645680652797233841325613790475055036203723208659771382397229523074769260383771663203086193) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d983efd995750871
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt8 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt9 : ((0 : Int) * ((65 * 2 ^ 520 : Nat) : Int) + (9744107995673709247650155321025510879969835999342328777248751174289351368985508943382945946063679332118261374423272202924291840948939753460078498068666470543 : Int) * 1) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (9744107995673709247650155321025510879969835999342328777248751174289351368985508943382945946063679332118261374423272202924291840948939753460078498068666470543 : Int) * 1 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G010082P01AtanSeries.lo) = N3.frac (9744107995673709247650155321025510879969835999342328777248751174289351368985508943382945946063679332118261374423272202924291840948939753460078498068666470543) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt13 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt14 : ((0 : Int) * ((65 * 2 ^ 520 : Nat) : Int) + (9744107995876622976230849944126769911561196536013109969169093568107645680652797233841325613790475055036203723208659771382397229523074769260383771663203086193 : Int) * 1) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (9744107995876622976230849944126769911561196536013109969169093568107645680652797233841325613790475055036203723208659771382397229523074769260383771663203086193 : Int) * 1 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G010082P01AtanSeries.hi) = N3.frac (9744107995876622976230849944126769911561196536013109969169093568107645680652797233841325613790475055036203723208659771382397229523074769260383771663203086193) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G010082P01AtanShifted.lo = N3.frac (9744107995673709247650155321025510879969835999342328777248751174289351368985508943382945946063679332118261374423272202924291840948939753460078498068666470543) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38823d967e4cdb0f
  have hBridge17 : q11EdgeS001G010082P01AtanShifted.hi = N3.frac (9744107995876622976230849944126769911561196536013109969169093568107645680652797233841325613790475055036203723208659771382397229523074769260383771663203086193) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5d44bb00119c7b0
  have hInt18 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt19 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt20 : (9744107995673709247650155321025510879969835999342328777248751174289351368985508943382945946063679332118261374423272202924291840948939753460078498068666470543 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (9744107995673709247650155321025510879969835999342328777248751174289351368985508943382945946063679332118261374423272202924291840948939753460078498068666470543 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G010082P01AtanSeries.lo) = q11EdgeS001G010082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt23 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt24 : (9744107995876622976230849944126769911561196536013109969169093568107645680652797233841325613790475055036203723208659771382397229523074769260383771663203086193 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (9744107995876622976230849944126769911561196536013109969169093568107645680652797233841325613790475055036203723208659771382397229523074769260383771663203086193 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G010082P01AtanSeries.hi) = q11EdgeS001G010082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G010082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f4018cdacea3bd1f : q11EdgeS001G010082P01AtanPositive.lo = N3.frac (6498524815323499114404140998324165205935426198003137349463216788965752660632206109497080695626966786944259908183254633917953133913058040163074468480556914588802701829812499) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e30e611384c4f89c : q11EdgeS001G010082P01AtanPositive.hi = N3.frac (6498524815327369386653290783230027692017043923690574551720881004627594652832940984271556373785324690069791262904188050926198907975696335436499334139211901356944320169299693) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P01AtanPositive_exact : atanP q11EdgeS001G010082P01AtanMagnitude = q11EdgeS001G010082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G010082P01AtanMagnitude q11EdgeS001G010082P01AtanReduced q11EdgeS001G010082P01AtanShifted q11EdgeS001G010082P01AtanPositive
    q11EdgeS001G010082P01AtanReduced_exact q11EdgeS001G010082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P01AtanMagnitude = N3.frac (317283012788687019287) (13866091693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13866091693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13866091693749999999 rfl
  have hInt7 : (1 : Int) * 13866091693750000000 < (317283012788687019287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303416921094937019286 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G010082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G010082P01AtanShifted.lo = N3.frac (9744107995673709247650155321025510879969835999342328777248751174289351368985508943382945946063679332118261374423272202924291840948939753460078498068666470543) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38823d967e4cdb0f
  have hBridge24 : q11EdgeS001G010082P01AtanShifted.hi = N3.frac (9744107995876622976230849944126769911561196536013109969169093568107645680652797233841325613790475055036203723208659771382397229523074769260383771663203086193) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5d44bb00119c7b0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt32 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt33 : ((157079632679489661923 : Int) * ((65 * 2 ^ 520 : Nat) : Int) - (9744107995876622976230849944126769911561196536013109969169093568107645680652797233841325613790475055036203723208659771382397229523074769260383771663203086193 : Int) * 100000000000000000000) * (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) = (6498524815323499114404140998324165205935426198003137349463216788965752660632206109497080695626966786944259908183254633917953133913058040163074468480556914588802701829812499 : Int) * 100000000000000000000 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082P01AtanShifted.hi) = N3.frac (6498524815323499114404140998324165205935426198003137349463216788965752660632206109497080695626966786944259908183254633917953133913058040163074468480556914588802701829812499) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt42 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt43 : ((314159265358979323847 : Int) * ((65 * 2 ^ 520 : Nat) : Int) - (9744107995673709247650155321025510879969835999342328777248751174289351368985508943382945946063679332118261374423272202924291840948939753460078498068666470543 : Int) * 200000000000000000000) * (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) = (6498524815327369386653290783230027692017043923690574551720881004627594652832940984271556373785324690069791262904188050926198907975696335436499334139211901356944320169299693 : Int) * 200000000000000000000 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082P01AtanShifted.lo) = N3.frac (6498524815327369386653290783230027692017043923690574551720881004627594652832940984271556373785324690069791262904188050926198907975696335436499334139211901356944320169299693) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G010082P01AtanPositive.lo = N3.frac (6498524815323499114404140998324165205935426198003137349463216788965752660632206109497080695626966786944259908183254633917953133913058040163074468480556914588802701829812499) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4018cdacea3bd1f
  have hBridge46 : q11EdgeS001G010082P01AtanPositive.hi = N3.frac (6498524815327369386653290783230027692017043923690574551720881004627594652832940984271556373785324690069791262904188050926198907975696335436499334139211901356944320169299693) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e30e611384c4f89c
  have hInt47 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt48 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt49 : (6498524815323499114404140998324165205935426198003137349463216788965752660632206109497080695626966786944259908183254633917953133913058040163074468480556914588802701829812499 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) = (6498524815323499114404140998324165205935426198003137349463216788965752660632206109497080695626966786944259908183254633917953133913058040163074468480556914588802701829812499 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082P01AtanShifted.hi) = q11EdgeS001G010082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt52 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt53 : (6498524815327369386653290783230027692017043923690574551720881004627594652832940984271556373785324690069791262904188050926198907975696335436499334139211901356944320169299693 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) = (6498524815327369386653290783230027692017043923690574551720881004627594652832940984271556373785324690069791262904188050926198907975696335436499334139211901356944320169299693 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082P01AtanShifted.lo) = q11EdgeS001G010082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G010082P01AtanValue_exact : atanI q11EdgeS001G010082P01AtanArgument = q11EdgeS001G010082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G010082P01AtanArgument q11EdgeS001G010082P01AtanMagnitude q11EdgeS001G010082P01AtanPositive q11EdgeS001G010082P01AtanValue
    q11EdgeS001G010082P01AtanMagnitude_exact q11EdgeS001G010082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P01AtanArgument = N3.frac (317283012788687019287) (13866091693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13866091693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13866091693749999999 rfl
  have hInt7 : (0 : Int) * 13866091693750000000 ≤ (317283012788687019287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317283012788687019287 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G010082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082P01AtanPositive.lo = N3.frac (6498524815323499114404140998324165205935426198003137349463216788965752660632206109497080695626966786944259908183254633917953133913058040163074468480556914588802701829812499) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4018cdacea3bd1f
  have hBridge10 : q11EdgeS001G010082P01AtanPositive.hi = N3.frac (6498524815327369386653290783230027692017043923690574551720881004627594652832940984271556373785324690069791262904188050926198907975696335436499334139211901356944320169299693) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e30e611384c4f89c
  have hInt11 : 0 < ((1239776611328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt12 : (1679087868895 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) ≤ (6498524815323499114404140998324165205935426198003137349463216788965752660632206109497080695626966786944259908183254633917953133913058040163074468480556914588802701829812499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3856463685656685718508590165227444734191665664918686565954406806635797915589785112982660249717249991395384887573712944431002777996708508503511238829284391803914500360372224 rfl
  have hInt13 : (6498524815323499114404140998324165205935426198003137349463216788965752660632206109497080695626966786944259908183254633917953133913058040163074468480556914588802701829812499 : Int) * 1099511627776 < ((1679087868895 : Int)+1) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 398944104608298712508556440648434163689968994937297660373871971889176019736291808365590870306425412900767801792115147880979655512942502465815847036904408196085499639627775 rfl
  have hBridge14 : (rdn q11EdgeS001G010082P01AtanPositive.lo) = N3.frac (1679087868895) 1099511627776 := root129_rdn_cert (1679087868895 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1239776611328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt16 : ((1679087868897 : Int)-1) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) < (6498524815327369386653290783230027692017043923690574551720881004627594652832940984271556373785324690069791262904188050926198907975696335436499334139211901356944320169299693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3856465235990661921376580556165215398279157853166426273604330043251522686958981980451997094440672481239195755057999906003572965684158532316051037182227870744413352407072767 rfl
  have hInt17 : (6498524815327369386653290783230027692017043923690574551720881004627594652832940984271556373785324690069791262904188050926198907975696335436499334139211901356944320169299693 : Int) * 1099511627776 ≤ (1679087868897 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 398942554274322509640566049710663499602476806689557952723948735273451248367094940896254025583002923056956934307828186308409467825492478653276048683960929255586647592927232 rfl
  have hBridge18 : (rup q11EdgeS001G010082P01AtanPositive.hi) = N3.frac (1679087868897) 1099511627776 := root129_rup_cert (1679087868897 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G010082P01AtanValue.lo = N3.frac (1679087868895) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G010082P01AtanValue.hi = N3.frac (1679087868897) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1679087868895 : Int) * 1099511627776 = (1679087868895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G010082P01AtanPositive.lo) = q11EdgeS001G010082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1679087868897 : Int) * 1099511627776 = (1679087868897 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G010082P01AtanPositive.hi) = q11EdgeS001G010082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G010082P01 : EV := ⟨⟨((-251324421225 : Rat) / 549755813888), ((-502648842447 : Rat) / 1099511627776)⟩, ⟨((778223662459 : Rat) / 1099511627776), ((194555915615 : Rat) / 274877906944)⟩, ⟨((1679087868895 : Rat) / 1099511627776), ((1679087868897 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G010082P01AtU_exact : edge q11EdgeS001G010082P01U q11EdgeS001G010082Y = q11EdgeS001G010082P01 := by
  refine q11Edge082_exact q11EdgeS001G010082P01U q11EdgeS001G010082Y q11EdgeS001G010082P01LogArgument q11EdgeS001G010082P01AtanArgument q11EdgeS001G010082P01LogValue q11EdgeS001G010082P01AtanValue q11EdgeS001G010082P01
    q11EdgeS001G010082P01LogArgument_exact q11EdgeS001G010082P01AtanArgument_exact q11EdgeS001G010082P01LogValue_exact q11EdgeS001G010082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P01U = N3.frac (317283012788687019287) (156484648155584502500) := rfl
  have hBridge5 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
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
  have hInt17 : 0 < (156484648155584502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156484648155584502499 rfl
  have hInt18 : (0 : Int) * 156484648155584502500 ≤ (317283012788687019287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317283012788687019287 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G010082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62593859262233801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62593859262233800 rfl
  have hInt22 : (0 : Int) * 62593859262233801 ≤ (5546436677500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5546436677500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G010082P01LogValue.lo = N3.frac (778223662459) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G010082P01LogValue.hi = N3.frac (194555915615) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (778223662459 : Int) * (1099511627776 : Int) = (778223662459 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P01LogValue.lo) = N3.frac (778223662459) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (194555915615 : Int) * (274877906944 : Int) = (194555915615 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P01LogValue.hi) = N3.frac (194555915615) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G010082P01AtanValue.lo = N3.frac (1679087868895) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G010082P01AtanValue.hi = N3.frac (1679087868897) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((778223662459 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-321287965317 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P01LogValue.lo) - (1 : Rat)) = N3.frac (-321287965317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156484648155584502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172056690215501352448494141440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (317283012788687019287 : Int) * (-321287965317 : Int) * (172056690215501352448494141440000 : Int) = (-101939213608524942502649766068979 : Int) * 156484648155584502500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P01LogValue.lo) - (1 : Rat))) = N3.frac (-101939213608524942502649766068979) (172056690215501352448494141440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5546436677500000 : Int) * (1679087868895 : Int) * (2150708627693766905606176768 : Int) = (291029829399516856136328125 : Int) * 62593859262233801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G010082Y * q11EdgeS001G010082P01AtanValue.lo) = N3.frac (291029829399516856136328125) (2150708627693766905606176768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172056690215501352448494141440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172056690215501352448494141440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-101939213608524942502649766068979 : Int) * 2150708627693766905606176768 + (291029829399516856136328125 : Int) * 172056690215501352448494141440000) * (172056690215501352448494141440000 : Int) = (-78656827256563594011743516068979 : Int) * 172056690215501352448494141440000 * 2150708627693766905606176768 := rfl
  have hBridge57 : ((q11EdgeS001G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P01AtanValue.lo)) = N3.frac (-78656827256563594011743516068979) (172056690215501352448494141440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((194555915615 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80321991329 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P01LogValue.hi) - (1 : Rat)) = N3.frac (-80321991329) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156484648155584502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43014172553875338112123535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (317283012788687019287 : Int) * (-80321991329 : Int) * (43014172553875338112123535360000 : Int) = (-25484803402051914872465269762423 : Int) * 156484648155584502500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P01LogValue.hi) - (1 : Rat))) = N3.frac (-25484803402051914872465269762423) (43014172553875338112123535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5546436677500000 : Int) * (1679087868897 : Int) * (2150708627693766905606176768 : Int) = (291029829399863508428671875 : Int) * 62593859262233801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G010082Y * q11EdgeS001G010082P01AtanValue.hi) = N3.frac (291029829399863508428671875) (2150708627693766905606176768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43014172553875338112123535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43014172553875338112123535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-25484803402051914872465269762423 : Int) * 2150708627693766905606176768 + (291029829399863508428671875 : Int) * 43014172553875338112123535360000) * (43014172553875338112123535360000 : Int) = (-19664206814054644703891832262423 : Int) * 43014172553875338112123535360000 * 2150708627693766905606176768 := rfl
  have hBridge77 : ((q11EdgeS001G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P01AtanValue.hi)) = N3.frac (-19664206814054644703891832262423) (43014172553875338112123535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172056690215501352448494141440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-502648842450 : Int) * 172056690215501352448494141440000 ≤ (-78656827256563594011743516068979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40114222732134027605863139639296 rfl
  have hInt80 : (-78656827256563594011743516068979 : Int) * 1099511627776 < ((-502648842450 : Int)+1) * 172056690215501352448494141440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131942467483367324842631001800703 rfl
  have hBridge81 : (rdn ((q11EdgeS001G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P01AtanValue.lo))) = N3.frac (-502648842450) 1099511627776 := root129_rdn_cert (-502648842450 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43014172553875338112123535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-502648842447 : Int)-1) * 43014172553875338112123535360000 < (-19664206814054644703891832262423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18837265564066670793531433418751 rfl
  have hInt84 : (-19664206814054644703891832262423 : Int) * 1099511627776 ≤ (-502648842447 : Int) * 43014172553875338112123535360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24176906989808667318592101941248 rfl
  have hBridge85 : (rup ((q11EdgeS001G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P01AtanValue.hi))) = N3.frac (-502648842447) 1099511627776 := root129_rup_cert (-502648842447 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G010082P01.g.lo = N3.frac (-251324421225) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-502648842450 : Int) * 549755813888 = (-251324421225 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P01AtanValue.lo))) = q11EdgeS001G010082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G010082P01.g.hi = N3.frac (-502648842447) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-502648842447 : Int) * 1099511627776 = (-502648842447 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P01AtanValue.hi))) = q11EdgeS001G010082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G010082P01.l.lo = N3.frac (778223662459) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (778223662459 : Int) * 1099511627776 = (778223662459 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P01LogValue.lo) = q11EdgeS001G010082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G010082P01.l.hi = N3.frac (194555915615) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (194555915615 : Int) * 274877906944 = (194555915615 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P01LogValue.hi) = q11EdgeS001G010082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G010082P01.a.lo = N3.frac (1679087868895) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1679087868895 : Int) * 1099511627776 = (1679087868895 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G010082P01AtanValue.lo = q11EdgeS001G010082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G010082P01.a.hi = N3.frac (1679087868897) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1679087868897 : Int) * 1099511627776 = (1679087868897 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G010082P01AtanValue.hi = q11EdgeS001G010082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G010082P01_exact : edge (q11EdgeS001G010082X - pinnedEdge 1) q11EdgeS001G010082Y = q11EdgeS001G010082P01 := by
  rw [q11EdgeS001G010082P01U_exact]
  exact q11EdgeS001G010082P01AtU_exact

end Li2Lean.P0.Q11Data
end
